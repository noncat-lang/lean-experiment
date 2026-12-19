import Lean
import LangSec
import LangSec.Check.Axioms
import LangSec.Check.Eval

/-!
# `lake exe check`

```
lake exe check [--json] Module...
```

Finds every declaration of type `LangSec.SiteSpec` (SQL), `LangSec.Shell.SiteSpec`
or `LangSec.Html.SiteSpec` defined in the given modules (which must be built
first) and reports, for each site:

* `PROVED`: `SiteSpec.verdict` is `proved`, which by `SiteSpec.verdict_sound`
  means syntactic confinement for every value the guards let through;
* `COUNTEREXAMPLE`: a value whose query does not lex as intended, with the query
  and its tokens;
* `NOT PROVED`: with the reason;
* `REJECTED`: the specification depends on `sorry` or on an axiom other than
  Lean's standard ones (for example, an encoder "proved" with `sorry`).

The verdict is computed by running `SiteSpec.verdict`, the same function the
soundness theorem is about.

Exit code: 0 if every site is proved, 1 otherwise, 2 on a usage error.
-/

namespace LangSec.Check

open Lean LangSec LangSec.Sql

def str (cs : List Char) : String := String.ofList cs

def tokenText : Token → String
  | .word s => s!"word({str s})"
  | .quotedIdent s => s!"ident({repr (str s)})"
  | .str s => s!"str({repr (str s)})"
  | .num s => s!"num({str s})"
  | .param s => s!"param({str s})"
  | .op c => s!"op({c})"
  | .comment => "comment"

def tokensText (toks : List Token) : String := " ".intercalate (toks.map tokenText)

def outcomeText : Except LexError (List Token) → String
  | .ok toks => tokensText toks
  | .error e => s!"lexer error: {SiteSpec.describeLexError e}"

def dialectName : Dialect → String
  | .postgres => "postgres"
  | .mysql => "mysql"

/-- The result for one site. -/
structure Report where
  decl : Name
  name : String
  dialect : String
  status : String
  /-- Detail lines for the text report. -/
  details : List String
  /-- Extra fields for the JSON report. -/
  fields : List (String × Json)

def Report.proved (r : Report) : Bool := r.status == "proved"

def Report.toJson (r : Report) : Json :=
  Json.mkObj ([("decl", Json.str r.decl.toString), ("name", Json.str r.name),
    ("dialect", Json.str r.dialect), ("status", Json.str r.status)] ++ r.fields)

def Report.toText (r : Report) : String :=
  let label := match r.status with
    | "proved" => "PROVED"
    | "counterexample" => "COUNTEREXAMPLE"
    | "not-proved" => "NOT PROVED"
    | _ => "REJECTED"
  let head := s!"{label}  {r.name}  [{r.decl}]"
  "\n".intercalate (head :: r.details.map ("    " ++ ·))

def report (decl : Name) (s : SiteSpec) (forbidden : Array Name) : Report :=
  let base : Report :=
    { decl, name := s.name, dialect := dialectName s.dialect, status := "", details := [],
      fields := [] }
  if !forbidden.isEmpty then
    let axs := forbidden.toList.map toString
    { base with
      status := "rejected"
      details := [s!"depends on: {", ".intercalate axs}"]
      fields := [("axioms", Json.arr (axs.map Json.str).toArray)] }
  else
    match s.verdict with
    | .proved skel =>
      { base with
        status := "proved"
        details := [s!"tokens: {tokensText (fill skel (s.holes.map fun _ => "<value>".toList))}"] }
    | .counterexample cx =>
      { base with
        status := "counterexample"
        details := [s!"hole:     {cx.hole}", s!"value:    {repr (str cx.value)}",
          s!"query:    {str cx.query}", s!"lexes to: {outcomeText cx.outcome}",
          s!"expected: {tokensText cx.expected}"]
        fields := [("hole", Json.num cx.hole), ("value", Json.str (str cx.value)),
          ("query", Json.str (str cx.query)), ("lexesTo", Json.str (outcomeText cx.outcome)),
          ("expected", Json.str (tokensText cx.expected))] }
    | .notProved reason =>
      { base with
        status := "not-proved"
        details := [reason]
        fields := [("reason", Json.str reason)] }

def coreTokensText (G : Core.Lang) (toks : List G.L.Tok) : String :=
  " ".intercalate (toks.map G.tokText)

def coreOutcomeText (G : Core.Lang) : Except G.L.Err (List G.L.Tok) → String
  | .ok toks => coreTokensText G toks
  | .error e => s!"lexer error: {G.errText e}"

/-- The report for a site of a generic language (shell, HTML). -/
def reportCore (G : Core.Lang) (decl : Name) (s : Core.Spec G) (forbidden : Array Name) :
    Report :=
  let base : Report :=
    { decl, name := s.name, dialect := G.name, status := "", details := [], fields := [] }
  if !forbidden.isEmpty then
    let axs := forbidden.toList.map toString
    { base with
      status := "rejected"
      details := [s!"depends on: {", ".intercalate axs}"]
      fields := [("axioms", Json.arr (axs.map Json.str).toArray)] }
  else
    match s.verdict with
    | .proved skel =>
      let lossy := (s.holes.zipIdx.filterMap fun ((g, _), i) =>
        match g with
        | .table t => if t.subst.isEmpty then none else some (i, t.subst.length)
        | _ => none)
      let notes := lossy.map fun (i, n) =>
        s!"hole {i}: the encoder replaces {n} characters instead of escaping them; the value is read back with these replacements"
      { base with
        status := "proved"
        details := s!"tokens: {coreTokensText G (Core.fill skel (s.holes.map fun _ => "<value>".toList))}" :: notes
        fields := if lossy.isEmpty then [] else
          [("replacements", Json.arr (lossy.toArray.map fun (i, n) =>
            Json.mkObj [("hole", Json.num i), ("characters", Json.num n)]))] }
    | .counterexample cx =>
      { base with
        status := "counterexample"
        details := [s!"hole:     {cx.hole}", s!"value:    {repr (str cx.value)}",
          s!"text:     {str cx.query}", s!"lexes to: {coreOutcomeText G cx.outcome}",
          s!"expected: {coreTokensText G cx.expected}"]
        fields := [("hole", Json.num cx.hole), ("value", Json.str (str cx.value)),
          ("query", Json.str (str cx.query)), ("lexesTo", Json.str (coreOutcomeText G cx.outcome)),
          ("expected", Json.str (coreTokensText G cx.expected))] }
    | .notProved reason =>
      { base with
        status := "not-proved"
        details := [reason]
        fields := [("reason", Json.str reason)] }

/-- The kinds of site specifications `check` knows. -/
inductive Kind where
  | sql
  | shell
  | html

def kinds : List Kind := [.sql, .shell, .html]

def Kind.typeName : Kind → Name
  | .sql => ``SiteSpec
  | .shell => ``Shell.SiteSpec
  | .html => ``Html.SiteSpec

def Kind.report (env : Environment) (decl : Name) (forbidden : Array Name) :
    Kind → Except String Report
  | .sql => (evalSpec env decl).map fun spec => Check.report decl spec forbidden
  | .shell =>
    (evalAs (Core.Spec Shell.lang) env decl).map fun spec =>
      reportCore Shell.lang decl spec forbidden
  | .html =>
    (evalAs (Core.Spec Html.lang) env decl).map fun spec =>
      reportCore Html.lang decl spec forbidden

def usage : String :=
  "usage: lake exe check [--json] Module...\n" ++
  "Checks every site specification (LangSec.SiteSpec, LangSec.Shell.SiteSpec,\n" ++
  "LangSec.Html.SiteSpec) defined in the given (built) modules."

def run (args : List String) : IO UInt32 := do
  let json := args.contains "--json"
  let mods := (args.filter (· != "--json")).map String.toName
  if mods.isEmpty then
    IO.eprintln usage
    return 2
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map fun m => { module := m }).toArray {}
  let mut decls : Array (Name × Kind) := #[]
  for (declName, info) in env.constants.toList do
    let some modIdx := env.getModuleIdxFor? declName | continue
    unless mods.contains env.header.moduleNames[modIdx.toNat]! do continue
    if declName.isInternal then continue
    if let some k := kinds.find? (fun k => info.type == mkConst k.typeName) then decls := decls.push (declName, k)
  decls := decls.qsort (·.1.toString < ·.1.toString)
  if decls.isEmpty then
    IO.eprintln s!"check: no site specification found in {mods}"
    return 2
  let mut reports : Array Report := #[]
  for (decl, kind) in decls do
    let forbidden ← forbiddenAxioms env decl
    match kind.report env decl forbidden with
    | .ok r => reports := reports.push r
    | .error e =>
      reports := reports.push
        { decl, name := decl.toString, dialect := "", status := "not-proved",
          details := [s!"cannot evaluate: {e}"], fields := [("reason", Json.str e)] }
  if json then
    IO.println (Json.arr (reports.map (·.toJson))).pretty
  else
    for r in reports do IO.println r.toText
    let proved := (reports.filter (·.proved)).size
    IO.println s!"\n{proved} of {reports.size} sites proved"
  return if reports.all (·.proved) then 0 else 1

end LangSec.Check

def main (args : List String) : IO UInt32 := LangSec.Check.run args
