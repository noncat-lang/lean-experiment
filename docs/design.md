# LangSec: design

Status: implemented for SQL, shell commands and HTML. The sections below were
agreed for v1 (SQL); §3a describes the later targets.

## 1. Goal

`LangSec` is a Lean 4 package for proving that software is free of injection
vulnerabilities. Lean is used **only as the proof language**. The software
being checked can be written in any language (Java, TypeScript, Python, ...).

Two use cases:

1. **Check existing software**: model its injection-relevant parts in Lean,
   then either prove them safe or find a concrete attack string.
2. **Build new software with an agent**: the agent writes the code and its
   Lean model, and must get a proof before the code counts as safe.

This is a new design. It takes the LangSec ideas, but it does not reuse any of
the libraries mentioned in `HANDOFF-langsec-lib-security-property.md` and does
not aim for compatibility with them.

## 2. Security property

- **Main property: syntactic confinement.** A query is built from a template
  with holes. For *every* value placed in a hole, the token structure of the
  result is the same, and the value ends up entirely inside exactly one data
  token (for example, one string literal).
- **Proof tool for single encoders: round trip.** For an encoder `encode` and
  the lexer's literal decoding `decode`, `decode(encode(v)) = v` and the
  encoded value never closes the literal. Confinement follows from this.

## 3. Scope of v1

- **Target language: SQL first.** Later targets, in this order: shell argv,
  then HTML (both done, see §3a). Prompt injection is out of scope (no formal
  grammar).
- **Token level.** SQL is modelled by a lexer, not a full grammar. For literal
  contexts, confinement at the token level implies confinement at the syntax
  level, because the parser only sees tokens.
- **Contexts:** string literals and number literals. Identifier contexts (for
  example, table names) are not covered.
- **Dialects:** the SQL model is parameterised by dialect. v1 has two:
  - standard SQL / PostgreSQL: `'...'`, a quote is escaped by doubling it;
  - MySQL with default settings: backslash escapes in addition.
- **Characters, not bytes.** SQL text is a sequence of Unicode characters.
  Byte-level attacks (for example, the GBK multibyte bypass of `addslashes`)
  are out of scope.

## 3a. Shell commands and HTML

Both reuse the SQL proof structure through a generic core (`LangSec/Core/`): a
lexer, a *context* (the places where a value may go, with a lexer for the
inside of such a place that does not see the content so far), replacement
tables and charset validators checked by evaluation, the site analysis with its
soundness theorem (`Core.analyze_sound`), and specifications with verdicts
(`Core.Spec.verdict_sound`). A new target needs its lexer and a handful of
lemmas about it, nothing else.

- **Shell (`LangSec/Shell/`)**: command lines for `sh -c`. The property is
  about argv: the command splits into exactly the intended words, and a value is
  part of exactly one argument word. Values may go between words, into an
  unquoted word, or inside `'...'` or `"..."`, never into the command name. The
  model fails closed on expansions (`$`, backticks), globbing, here-documents,
  process substitution and shell keywords. Not covered: whether the program
  treats an argument as code (`sh -c`, `eval`, `find -exec`) or as an option
  (a value starting with `-`).
- **HTML (`LangSec/Html/`)**: the WHATWG tokenizer where the model covers a
  construct, errors elsewhere. Values may go into text and quoted attribute
  values. Not into event handlers, `style`, `srcdoc`, `srcset`, `<meta
  content>`, or a URL attribute whose scheme the constant text does not fix yet
  (the value could start with `javascript:`); not into raw text elements such as
  `script`, comments, unquoted values or the inside of a tag. The property is
  about tokens, not about the tree the tree builder makes from them.

## 4. Building blocks

- **Encoders**, in two forms:
  - **Replacement table** (character → replacement text). Safety is proved
    *once*, generically, for every table that satisfies a set of checkable
    conditions. The conditions are checked by `decide`, so a concrete table
    needs no hand-written proof, and a violation yields a counterexample.
  - **Arbitrary Lean function** `String → String`, with its own proof, for
    encoders that are not tables.
  - **Lossy tables** (shell and HTML). Some encoders replace characters
    instead of escaping them: the OWASP Java Encoder writes a space for control
    characters and non-characters. A table says so with `subst` (`(c, d)`: `c`
    is written so that it is read back as `d`). The guarantee is then the same
    token structure, with the value read back with these replacements made
    (`Core.Spec.normalizeAll` in `verdict_sound`); without `subst` it is read
    back exactly. `lake exe check` names the holes with such an encoder. The
    SQL checks ignore `subst` and require an exact read-back.
- **Validators** are first-class next to encoders. In a number context
  escaping does not help. A validator accepts or rejects a value, and the
  proof is: every accepted value becomes exactly one number token.
- **Query sites.** The agent gives only the template: its constant text parts
  and, for each hole, the encoder or validator used. Lean computes the context
  of every hole from the lexer model itself and checks that the building block
  fits that context. A hole in a forbidden position (for example, bare SQL
  code) is a finding.
- **Hole positions.** A string hole must be inside a string literal. Constant
  text may come before and after it in the same literal (`LIKE '%<hole>%'`),
  but each literal holds at most one hole and must close before the next hole.
  The proof is about structure only: `%` and `_` in a value still act as `LIKE`
  wildcards, which is a question of meaning, not of injection. A number hole
  must stand between two tokens and be followed by a character that ends a
  number. Other positions are reported as "not checkable".
- **Parameterised queries** (`PreparedStatement`, `$1`, `?`) count as a safe
  sink by assumption, without proof. Their safety depends on the database
  driver. They are listed in the trusted base.
- **Counterexample search** is part of v1: `decide` for small inputs plus
  random search, run before or when a proof fails.

## 5. From source code to the Lean model

There is no per-language front end. Instead:

1. An **LLM agent** reads the source and writes the Lean model (encoder table
   or function, and the template of each query site).
2. A **differential test** checks the translation:
   - Lean generates inputs, biased towards dangerous characters
     (`'`, `\`, `"`, NUL, newline, non-ASCII);
   - it sends them as JSON lines on stdin to a small **adapter** in the target
     language, which calls the real function and writes the result to stdout;
   - Lean compares each result with its model. They must be equal.

The adapter is the only language-specific part and is written by the agent.
Test inputs are valid Unicode scalar values only; strings with lone surrogates
are not covered.

The package does not generate code in target languages. Encoders are written
by the agent in the target language and proved via their Lean model.

## 6. Trusted base (not proved)

- That the agent translated the code correctly. Mitigated, not proved, by the
  differential test.
- That the Lean lexer model matches the real database. Checked by tests taken
  from the documentation, by review, and in CI against PostgreSQL 17 and MySQL
  8.4 (`lake exe db-cases`, `scripts/test-databases.sh`): string literals
  (random bodies, escape sequences, and values written by the proved
  encoders), numbers, and comments must give exactly the value the model
  predicts. Other server versions and settings are not tested; the test asserts
  the settings the model assumes (`standard_conforming_strings = on`; no
  `ANSI_QUOTES` or `NO_BACKSLASH_ESCAPES`). The comparison found one model bug,
  now fixed: in MySQL a newline right after `--` ends the comment at once.
- That the shell model matches `sh`. Checked in CI against dash and bash
  (`lake exe shell-cases`, `scripts/test-shells.sh`): the argv a shell gives
  `printargs <text>` must be exactly the model's words.
- That the HTML model matches the WHATWG tokenizer. Checked in CI against
  html5lib (`lake exe html-cases`, `scripts/test-html.sh`). Browsers are not
  tested directly.
- That the connection uses UTF-8.
- That parameterised queries are safe in the database driver.
- Strings with lone surrogates.
- Lean itself and its kernel.

## 7. Tools and process

- **`lake exe check`** reports, for each query site, one of: *proved*,
  *counterexample: ...*, or *not checkable*. Output is both human-readable and
  JSON. It rejects any result that relies on `sorry` or on axioms other than
  Lean's standard ones (`propext`, `Quot.sound`, `Classical.choice`).
- **CI of this repo:** `lake build`, no `sorry`, and `#print axioms` on the
  main theorems shows only the standard axioms. There is no further
  development pipeline.
- **Agent skill** `.claude/skills/verify-injection/` gives agents the loop:
  write code → write the Lean model → `lake exe check` → differential test →
  on a counterexample, fix the code, never the check.

## 8. Dependencies and conventions

- Lean pinned to the current stable release via `lean-toolchain`.
- No dependencies beyond Lean itself: no Mathlib, no Batteries, no
  `Plausible`. Random inputs come from a small generator of our own
  (`LangSec/DiffTest.lean`).
- Namespace `LangSec`, modules such as `LangSec.Sql.Lexer`,
  `LangSec.Encoder.Table`, `LangSec.Site`. The later targets are in
  `LangSec.Shell` and `LangSec.Html`, on top of `LangSec.Core`.
- All code, comments and documents are in English.

## 9. Demos (`examples/`)

One small program each in Java, TypeScript and Python, each with at least:

- a **safe** escaper for PostgreSQL;
- an escaper that is **unsafe only under MySQL**: it doubles quotes, so
  `\'` breaks out of the literal;
- a **number site without a validator**: counterexample `1 OR 1=1`.

Together these show all three outcomes (proved, counterexample, differential
test) on real code, for both use cases.
