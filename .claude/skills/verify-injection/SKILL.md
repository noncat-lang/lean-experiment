---
name: verify-injection
description: Prove with Lean and the LangSec package that the SQL queries, shell command lines or HTML a program builds are free of injection, or find a concrete attack. Use when asked to check existing code for SQL injection, command injection or XSS, or when writing new code that builds SQL, `sh -c` command lines or HTML from strings, in any language (Java, TypeScript, Python, ...).
---

# Verify a program's SQL queries, shell commands and HTML with LangSec

You model each place where the program builds a SQL query as a Lean
`LangSec.SiteSpec`, let Lean decide whether it is injection-free, and test that
your model matches the real code. Read `docs/design.md` once for the background.

The ground rule: **you may change the program, never the check.** A failing
check is information. Do not weaken the model, the guards, the tests or the
LangSec library to get a green result.

## 1. Find the query sites

Find every place where SQL text is built from values: string concatenation,
formatting or templates that end up in `execute`, `query`, `prepareStatement`
and similar. For each site note:

- the dialect (PostgreSQL or MySQL; anything else is not covered: report it);
- the constant text, character for character, including spaces and quotes;
- each value inserted, and exactly what the code does to it first: an escaping
  function, a validation, or nothing.

Parameterised queries (`$1`, `?` with bound parameters) need no site: the
driver keeps the value out of the query text. Note them as safe by assumption.

## 2. Write the model

If the project has no Lean setup yet, add a small Lake project next to the code
(for example in `langsec/`), with the same `lean-toolchain` as LangSec and this
`lakefile.toml`:

```toml
name = "model"
defaultTargets = ["Model"]

[[require]]
name = "langsec"
git = "https://github.com/noncat-lang/langsec-lean"
rev = "main"   # better: pin a commit

[[lean_lib]]
name = "Model"
```

Run `lake update` once, then put the specifications in modules of `Model`.
`tests/consumer/` in the LangSec repository is a complete example for Python,
Java and TypeScript code, and `examples/lean/Demo/` has more. One `SiteSpec` per
site:

```lean
import LangSec
open LangSec LangSec.Sql LangSec.Encoder

/-- `escape_sql` in src/db.py: doubles single quotes. -/
def escapeSql : Table := .ofStrings [('\'', "''")]

def findUser : SiteSpec where
  name := "find_user in src/db.py"
  dialect := .postgres
  pre := "SELECT * FROM users WHERE name = '"
  holes := [(.table '\'' escapeSql, "'")]
```

Choose each hole's guard by what the code **actually does**, not by what it
should do:

| The code | Guard |
|---|---|
| a character-replacement escaper | `.table q t`, with `t` listing every replacement |
| a check that accepts exactly non-empty ASCII digit strings | `.digits` |
| no escaping, inside quotes `q` | `.rawStr q` |
| no validation, in a number position | `.rawNum` |
| another escaper or validator | `.encoder q f proof` / `.validator f proof`, with a real proof |

Never write `sorry`, `admit`, `axiom` or `native_decide`: the checker rejects
specifications that depend on them.

## 3. Check

```sh
lake build MyModel
lake exe check MyModel
```

- `PROVED`: injection-free for every value the guards let through
  (`SiteSpec.verdict_sound`), provided the model matches the code (step 4).
- `COUNTEREXAMPLE`: a concrete attack value, the query it produces and its
  tokens. This is a real finding.
- `NOT PROVED`: the site is outside the model (for example, a string hole in
  identifier position such as `ORDER BY <hole>`, two holes in one literal, or an
  unsupported SQL construct). Report it; do not call it safe. A hole inside a
  literal with constant text around it (`LIKE '%<hole>%'`) is supported; note
  that `%` and `_` in the value still act as wildcards, which the proof does not
  cover.
- `REJECTED`: the specification depends on `sorry` or an extra axiom. Fix the
  specification.

## 4. Test the model against the code

For every hole whose guard is not `raw`, write an adapter: a small program in
the target language that calls the real escaper or validator. It reads
`{"input": "..."}` lines from stdin and answers each line with
`{"output": "..."}` (escaper) or `{"accept": true|false}` (validator; answer
`false` if the code rejects by throwing), flushing after each line. Then:

```sh
lake exe difftest MyModel MyModel.findUser 0 -- python3 adapter.py escape_sql
```

A mismatch means your model is wrong about the code. Fix the **model** so that
it describes the code as it is (often the code then turns out to be unsafe), or
fix the **code**. Never drop the adapter or narrow its inputs.

## 5. Act on the result

- Checking existing code: report every site with its verdict and, for each
  counterexample, the value and the query. Report what is outside the model.
- Building new code: prefer parameterised queries. If the code must build SQL
  text, use an escaper and a validator that the check proves and the
  differential test confirms, and keep the specification and the adapter next
  to the code. Repeat steps 3 and 4 after every change to a query.

Always state the trust base with the result: the model's translation of the
code (tested, not proved), the SQL lexer model (tested against the
documentation and in CI against PostgreSQL 17 and MySQL 8.4), a UTF-8
connection, the driver for parameterised queries.

## Shell commands and HTML

The same loop works for command lines run through a shell (`subprocess` with
`shell=True`, `os.system`, `child_process.exec`, `Runtime.exec` with `sh -c`) and
for HTML built from strings. Use `LangSec.Shell.SiteSpec` or
`LangSec.Html.SiteSpec` instead of `SiteSpec`; there is no dialect, and the guard
does not name the hole's place (the analysis finds it):

| The code | Guard |
|---|---|
| a character-replacement escaper (`html.escape`, `'` → `'\''`) | `.table t` |
| Python's `shlex.quote` | `.encoder .none shlexQuote shlexQuote_none` (between words) or `.encoder .plain shlexQuote shlexQuote_plain` (inside a word) |
| a check that accepts only non-empty values of some characters | `.charset allowed` |
| another escaper or validator | `.encoder s0 f proof` / `.validator allowed f proof` |
| nothing | `.raw` |

Ready-made tables: `Shell.sqEscape` (inside `'...'`), `Shell.dqEscape` (inside
`"..."`), `Html.pyHtmlEscape`, `Html.pyHtmlEscapeNoQuote`, `Html.htmlEscape` (Spring's
`HtmlUtils.htmlEscape(s, "UTF-8")`), `Html.springHtmlEscape` (Spring's
`HtmlUtils.htmlEscape(s)` without an encoding, which also writes named
references such as `&auml;`), and the OWASP Java Encoder's `Encode.forHtml`,
`forHtmlContent` and `forHtmlAttribute` as `Html.owaspForHtml`,
`Html.owaspForHtmlContent` and `Html.owaspForHtmlAttribute`. Use the one for the
function the code calls, even where another would also be safe.

An escaper that replaces some characters instead of escaping them (OWASP writes
a space for control characters) needs those characters in the table's `subst`
(`{ entries := ..., subst := [(c, ' ')] }`); otherwise the check reports the
first such character as a counterexample even though nothing is injected. A
proved site then says which holes have such an encoder. Examples: `LangSec/Examples/ShellSpecs.lean`,
`LangSec/Examples/HtmlSpecs.lean`.

What `NOT PROVED` means there, and what to report beyond the verdict:

- Shell: a value in the command name, after `>` without a space, right before a
  redirection, or inside `$`/backticks/globbing (outside the model). Even a
  proved site passes the value as one argument only: report it if the command
  runs its argument as code (`sh -c`, `eval`, `find -exec`, `ssh`) or the value
  can start with `-` without a `--` before it.
- HTML: a value inside `<script>`/`<style>`/`<textarea>`, an event handler
  (`on*`), `style`, `srcdoc`, an unquoted attribute, or a URL attribute whose
  scheme is not fixed by constant text before the hole (`href="` + value can be
  `javascript:`; `href="/users/` + value cannot). Prefer a template engine with
  auto-escaping for new code; model the escaping it does.

Trust base: the shell model is tested in CI against dash and bash, the HTML
model against html5lib (not against browsers directly).
