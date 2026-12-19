import Lean
import LangSec

/-!
# `lake exe html-cases`

```
lake exe html-cases [--count N] [--seed S]
```

Writes test cases for comparing the HTML model with html5lib, an implementation
of the WHATWG tokenizer, one JSON object per line:
`{"text": "...", "expect": [token, ...]}` or `"expect": "reject"`.

Tokens: `["text", s]`, `["start", name, [[attr, value], ...], selfClosing]`,
`["end", name]`, `["comment"]`, `["doctype"]`; consecutive text is merged and empty
text dropped. `scripts/test-html.py` tokenizes each text with html5lib and checks
that it gets exactly these tokens.

The texts are random documents built from HTML fragments and random characters,
and values written with the encoders the package proves safe, in text and in
double- and single-quoted attribute values.
-/

namespace LangSec.Check.HtmlCases

open Lean LangSec LangSec.Html LangSec.DiffTest

def str (cs : List Char) : Json := Json.str (String.ofList cs)

/-- The model's tokens as JSON: start tags with their attributes, text merged. -/
partial def toJson : List Tok → List Json → Option (List Json)
  | [], out => some out.reverse
  | .text s :: rest, out =>
    match out with
    | j :: out' =>
      match j with
      | .arr #[.str "text", .str t] =>
        toJson rest (Json.arr #["text", Json.str (t ++ String.ofList s)] :: out')
      | _ => toJson rest (Json.arr #["text", str s] :: out)
    | [] => toJson rest [Json.arr #["text", str s]]
  | .startTag n :: rest, out =>
    let (attrs, rest') := rest.span (fun | .attr .. => true | _ => false)
    let attrJ := attrs.filterMap fun | .attr a v => some (Json.arr #[str a, str v]) | _ => none
    match rest' with
    | .tagEnd sc :: rest'' =>
      toJson rest'' (Json.arr #["start", str n, Json.arr attrJ.toArray, Json.bool sc] :: out)
    | _ => none
  | .endTag n :: rest, out => toJson rest (Json.arr #["end", str n] :: out)
  | .comment :: rest, out => toJson rest (Json.arr #["comment"] :: out)
  | .doctype :: rest, out => toJson rest (Json.arr #["doctype"] :: out)
  | _ :: _, _ => none

def dropEmpty (js : List Json) : List Json :=
  js.filter fun j => j != Json.arr #["text", ""]

def mkCase (text : List Char) : Json :=
  let e : Json :=
    match Html.lex (String.ofList text) with
    | .ok toks =>
      match toJson toks [] with
      | some js => Json.arr (dropEmpty js).toArray
      | none => "reject"
    | .error _ => "reject"
  Json.mkObj [("text", str text), ("expect", e)]

def fragments : List String :=
  ["<p>", "</p>", "<a href=\"/x\">", "</a>", "<br/>", "<br>", "<!-- c -->", "<!---->", "&amp;",
   "&lt;", "&gt;", "&quot;", "&#39;", "&#x27;", "&nbsp;", "<b title='t'>", "<i title=\"t\">",
   "<img alt=x>", "<input disabled>", "<script>", "</script>", "<style>", "</style>",
   "<title>", "</title>", "<textarea>", "</textarea>", "<!DOCTYPE html>", "<div id = \"d\">",
   "</div>", "<", ">", "&", "\"", "'", "=", "/", "-", "!", "<!--", "-->", "<a ", " ", "\n",
   "<P CLASS=\"X\">", "</SCRIPT>", "</scriptx>", "<a b='", "' c=\"", "\">"]

def genDoc (r : Rng) : List Char × Rng := Id.run do
  let (n, r) := r.below 8
  let mut r := r
  let mut out : List Char := []
  for _ in [0:n + 1] do
    let (k, r') := r.below 3
    r := r'
    if k == 0 then
      let (v, r'') := genInput r
      r := r''
      out := out ++ v
    else
      let (f, r'') := r.pick fragments
      r := r''
      out := out ++ f.toList
  return (out, r)

def safeEncoders : List (String × String × LangSec.Encoder.Table) :=
  [("<p>", "</p>", pyHtmlEscape), ("<p>", "</p>", pyHtmlEscapeNoQuote),
   ("<a title=\"", "\">", pyHtmlEscape), ("<a title='", "'>", pyHtmlEscape),
   ("<a title=\"", "\">", htmlEscape), ("<a title='", "'>", owaspForHtml),
   ("<p>", "</p>", springHtmlEscape), ("<a title=\"", "\">", springHtmlEscape)]

/-- Every named reference the model covers, in text and in both kinds of attribute values,
and Spring's escaper applied to every character it escapes. -/
def refCases : List Json :=
  (Html.namedRefs.flatMap fun (n, _) =>
    ["<p>&" ++ n ++ ";</p>", "<a title=\"&" ++ n ++ ";\">", "<a title='x&" ++ n ++ ";y'>"].map
      fun d => mkCase d.toList) ++
  (["<p>", "<a title=\""].zip ["</p>", "\">"]).map fun (pre, post) =>
    mkCase (pre.toList ++ springHtmlEscape.encode (springHtmlEscape.entries.map Prod.fst) ++ post.toList)

def cases (seed : UInt64) (count : Nat) : List Json := Id.run do
  let mut out : Array Json := #[]
  let mut r : Rng := ⟨seed⟩
  for _ in [0:count] do
    let (d, r') := genDoc r
    r := r'
    out := out.push (mkCase d)
  for v in seedInputs ++ inputs (seed + 3) count do
    if v.all (fun c => c != '\x00' && c != '\r') then
      for (pre, post, t) in safeEncoders do
        out := out.push (mkCase (pre.toList ++ t.encode v ++ post.toList))
  return out.toList ++ refCases

def parseArgs : List String → Nat × UInt64 → Except String (Nat × UInt64)
  | [], o => .ok o
  | "--count" :: n :: rest, (_, s) =>
    match n.toNat? with
    | some k => parseArgs rest (k, s)
    | none => .error s!"--count: not a number: {n}"
  | "--seed" :: n :: rest, (c, _) =>
    match n.toNat? with
    | some k => parseArgs rest (c, k.toUInt64)
    | none => .error s!"--seed: not a number: {n}"
  | a :: _, _ => .error s!"unknown argument: {a}"

def run (args : List String) : IO UInt32 := do
  match parseArgs args (2000, 1) with
  | .error e =>
    IO.eprintln s!"html-cases: {e}\nusage: lake exe html-cases [--count N] [--seed S]"
    return 2
  | .ok (count, seed) =>
    let stdout ← IO.getStdout
    for c in cases seed count do
      stdout.putStrLn c.compress
    return 0

end LangSec.Check.HtmlCases

def main (args : List String) : IO UInt32 := LangSec.Check.HtmlCases.run args
