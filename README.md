# LangSec

A Lean 4 package for proving that software is free of injection
vulnerabilities. Lean is used only as the proof language; the software being
checked can be written in any language. See [`docs/design.md`](docs/design.md).

Status:

- done: the SQL lexer model for PostgreSQL and MySQL (`LangSec/Sql/Lexer.lean`),
  tested against cases from the database documentation (`LangSecTest/`);
- done: replacement-table encoders (`LangSec/Encoder/Table.lean`) with a generic
  proof that every table passing a decidable check is safe for string literals
  (`Table.stringSafe`), and real-world tables with proofs and counterexamples
  (`LangSec/Encoder/Examples.lean`, `LangSecTest/Encoder/Table.lean`);
- done: validators for number contexts (`LangSec/Validator/Number.lean`): the
  `NumSafe` property, a digits validator proved safe, and a proof that a number
  context without a validator is unsafe;
- done: query sites (`LangSec/Site.lean`): `analyze` works out the context of
  every hole from the lexer model, and `analyze_sound` proves syntactic
  confinement: the query lexes to the skeleton with each hole filled by its value.
  `LangSec/Examples/Sites.lean` proves a two-hole query injection-free for all
  values;
- done: `lake exe check` (`LangSec/Check/Main.lean`) for site specifications
  (`LangSec/Spec.lean`), with `verdict_sound` proving that a `proved` verdict
  means syntactic confinement;
- done: `lake exe difftest` (`LangSec/Check/DiffTest.lean`), which compares a
  hole's real encoder or validator with its Lean model;
- done: the agent skill `.claude/skills/verify-injection/` and demos in
  Python, Java and TypeScript (`examples/`, see `examples/README.md`);
- done: an integration test that uses LangSec as a dependency from another
  Lake project (`tests/consumer/`);
- done: a comparison of the lexer model with real PostgreSQL and MySQL servers
  (`lake exe db-cases`, `scripts/test-databases.sh`, run in CI);
- done: shell commands (`LangSec/Shell/`) and HTML (`LangSec/Html/`) as further
  targets, on a generic core (`LangSec/Core/`), each compared in CI with real
  implementations (dash and bash; html5lib).

## Build

```sh
lake build --wfail       # builds and runs the tests; warnings (including `sorry`) fail the build
lake exe axiom-audit     # fails if any LangSec declaration uses sorry or a non-standard axiom
```

## Using LangSec from another project

Add it as a dependency in the project's `lakefile.toml`, with the same
`lean-toolchain` as this repository:

```toml
[[require]]
name = "langsec"
git = "https://github.com/noncat-lang/langsec-lean"
rev = "main"   # better: pin a commit
```

`lake exe check` and `lake exe difftest` then work from that project.
`tests/consumer/` is such a project, with Python, Java and TypeScript code that
builds SQL, Java code that builds HTML with `+` (with a hand-written escaper, and
with the OWASP Java Encoder), and their models; `scripts/test-consumer.sh` runs it
in CI. `scripts/test-spring.sh` adds a Spring Boot app (`tests/consumer/spring`)
and sends it real requests: the counterexamples inject, the proved sites keep
their structure. Both use a path dependency; `scripts/test-git-consumer.sh [REV]`
also checks the real thing: a fresh project that requires LangSec by git URL at a
pushed commit (CI passes the commit under test), builds a SQL, a shell and an HTML
site against it, and runs `lake exe check` and `lake exe difftest` there.

## Checking a program's query sites

Describe each query-building site as a `LangSec.SiteSpec` in a Lean module, build
it, and run the checker on it:

```sh
lake build MyModel
lake exe check MyModel          # or: lake exe check --json MyModel
```

Each site is reported as `PROVED`, `COUNTEREXAMPLE` (with the value, the query
and its tokens), `NOT PROVED` (with the reason) or `REJECTED` (its proofs use
`sorry` or a non-standard axiom). The exit code is 0 only if every site is
proved. See `LangSec/Examples/Specs.lean` for one example of each verdict:

```sh
lake exe check LangSec.Examples.Specs
```

The checker computes the verdict by running `SiteSpec.verdict` as compiled code;
`SiteSpec.verdict_sound` is the theorem about that function.

## Testing the model against the real code

A specification is only as good as its translation of the code. `lake exe
difftest` runs the real encoder or validator of one hole and its Lean model on
the same inputs (biased towards quotes, backslashes, NUL, non-ASCII text and
non-ASCII digits) and reports every difference:

```sh
lake exe difftest MyModel MyModel.mySite 0 -- python3 adapter.py
```

The adapter is a small program in the target language that calls the real
function. It reads `{"input": "..."}` lines on stdin and answers each with
`{"output": "..."}` (an encoder) or `{"accept": true|false}` (a validator) on
stdout. See `tests/difftest/` for adapters, and `LangSec/Check/DiffTest.lean`
for the options (`--count`, `--seed`, `--max-mismatches`).

## Shell commands and HTML

The same works for command lines run with `sh -c` and for HTML. Specifications
have the types `LangSec.Shell.SiteSpec` and `LangSec.Html.SiteSpec`; the guard
does not name the place of the hole, the analysis finds it:

```lean
import LangSec
open LangSec LangSec.Shell LangSec.Html

def convert : Shell.SiteSpec where
  name := "thumbnail in app.py"
  pre := "convert "
  holes := [(.encoder .none shlexQuote shlexQuote_none, " -resize 50% out.png")]

def greeting : Html.SiteSpec where
  name := "greeting in views.py"
  pre := "<p>Hello, "
  holes := [(.table pyHtmlEscape, "!</p>")]
```

Guards: `.table t` (a replacement table, checked for the place the analysis
found; a table may list characters it replaces rather than escapes in `subst`,
as the OWASP Java Encoder's `Html.owaspForHtml`, `Html.owaspForHtmlContent` and
`Html.owaspForHtmlAttribute` do for control characters), `.encoder s0 f proof`, `.charset allowed` (a validator for non-empty
values of these characters), `.validator allowed f proof`, `.raw`. See
`LangSec/Examples/ShellSpecs.lean` and `LangSec/Examples/HtmlSpecs.lean`, and
the module docs of `LangSec/Shell/Lexer.lean` and `LangSec/Html/Lexer.lean` for
what each model covers. In short: shell values go into argument words, never
the command name; HTML values go into text and quoted attribute values, not
into scripts, event handlers, `style`, or URL attributes whose scheme is not
fixed before the hole.

`scripts/test-shells.sh` compares the shell model with dash and bash, and
`scripts/test-html.sh` compares the HTML model with html5lib (`pip install
html5lib`).

## Testing the lexer model against real databases

The proofs are about the lexer model, so the model must match the database.
`scripts/test-databases.sh` generates queries with `lake exe db-cases`, lets the
model predict each result (a string literal's content, a number, or `1` after
a comment), and checks that PostgreSQL and MySQL return exactly that. CI runs it
against PostgreSQL 17 and MySQL 8.4. Locally, for example:

```sh
docker run -d -e POSTGRES_PASSWORD=pw -p 5432:5432 postgres:17
docker run -d -e MYSQL_ROOT_PASSWORD=pw -p 3306:3306 mysql:8.4
pip install "psycopg[binary]" pymysql
PGHOST=127.0.0.1 PGUSER=postgres PGPASSWORD=pw MYSQL_PASSWORD=pw scripts/test-databases.sh
```

The model may reject queries the database accepts (it fails closed); those are
counted, not compared.

Lean version: see `lean-toolchain`. No dependencies beyond Lean itself: no
Mathlib, no Batteries. Random inputs for the differential test come from a small
generator of our own (`LangSec/DiffTest.lean`).
