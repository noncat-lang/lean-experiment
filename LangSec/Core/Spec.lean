import LangSec.Core.Site

/-!
# Generic site specifications and verdicts

The generic version of `LangSec/Spec.lean`. A `Lang` bundles a lexer, its
context, and what the report needs (names, how to print tokens, attack values).
A `Spec G` describes one site of a program in language `G`: the constant text,
and for each hole how the program guards it. The guard does not say where the
hole is; the analysis finds that, and the guard is checked for that place.

`Spec.verdict` returns `proved`, `counterexample` or `notProved`, and
`Spec.verdict_sound` proves that `proved` means syntactic confinement for every
value the guards let through. Each value is read back as itself, or, for a table
with `subst` entries (a lossy encoder), with those replacements made
(`Guard.normalize`).
-/

namespace LangSec.Core

open LangSec.Encoder Lexer

/-- A target language: a lexer, the places where values may go, and what reports need. -/
structure Lang where
  L : Lexer
  C : Context L
  name : String
  tokText : L.Tok → String
  errText : L.Err → String
  /-- Values to try as an attack on a hole whose guard is not proved safe. -/
  attacks : List String
  /-- A harmless value, used for the other holes in a counterexample. -/
  sample : String
  /-- Tokens that show an injection; counterexamples that produce one are preferred. -/
  marker : L.Tok → Bool

variable {G : Lang}

/-- How the program guards a hole. -/
inductive Guard (G : Lang) where
  /-- A replacement-table encoder. Checked by `tableCheckAt` at the hole's place. -/
  | table (t : Table)
  /-- Any encoder, with a proof that it is safe in sub-mode `s0`. -/
  | encoder (s0 : G.C.S) (enc : List Char → List Char)
      (safe : ∀ v, G.C.ValidValue v → G.C.EncOk s0 enc v)
  /-- A validator that accepts only non-empty values of `allowed` characters. -/
  | charset (allowed : List Char)
  /-- Any validator, with a proof that it accepts only what `charset allowed` accepts. -/
  | validator (allowed : List Char) (accept : List Char → Bool)
      (sub : ∀ v, accept v = true → G.C.CharsetAccepts allowed v)
  /-- No encoding and no validation. -/
  | raw

namespace Guard

/-- How the value is written. -/
def encode : Guard G → List Char → List Char
  | .table t => t.encode
  | .encoder _ enc _ => enc
  | .charset _ | .validator .. | .raw => id

/-- How the value is read back: with a table's `subst` replacements made, else as is. -/
def normalize : Guard G → List Char → List Char
  | .table t => t.normalize
  | .encoder .. | .charset _ | .validator .. | .raw => id

/-- The values the program lets through this guard. -/
def Accepts : Guard G → List Char → Prop
  | .table _, v | .encoder .., v | .raw, v => G.C.ValidValue v
  | .charset allowed, v => G.C.CharsetAccepts allowed v
  | .validator _ accept _, v => accept v = true

/-- Whether the guard is proved safe in sub-mode `s0`. -/
def safeAt : Guard G → G.C.S → Bool
  | .table t, s0 => G.C.tableCheckAt s0 t
  | .encoder s0' .., s0 => decide (s0' = s0)
  | .charset allowed, s0 | .validator allowed .., s0 => G.C.charsetOk s0 allowed
  | .raw, _ => false

theorem encOk_of_safeAt {g : Guard G} {s0 : G.C.S} (hs : g.safeAt s0 = true) {v : List Char}
    (hv : g.Accepts v) : G.C.EncOkAs s0 g.encode v (g.normalize v) := by
  cases g with
  | table t => exact Context.encOkAs_of_tableCheckAt hs v hv
  | encoder s0' enc safe =>
    simp only [safeAt, decide_eq_true_eq] at hs
    subst hs
    exact safe v hv
  | charset allowed => exact Context.encOk_of_charset hs v hv
  | validator allowed accept sub => exact Context.encOk_of_charset hs v (sub v hv)
  | raw => simp [safeAt] at hs

end Guard

/-- One site of a program in language `G`. -/
structure Spec (G : Lang) where
  /-- A name for the report, for example the function and file it models. -/
  name : String
  /-- The constant text before the first hole. -/
  pre : String
  /-- The holes, each with its guard and the constant text after it. -/
  holes : List (Guard G × String)

namespace Spec

/-- The site as used by the analysis. -/
def toSite (s : Spec G) : Site :=
  ⟨s.pre.toList, s.holes.map fun (g, part) => (g.encode, part.toList)⟩

/-- Every value is let through by its guard, one value per hole. -/
def AllAccepted : List (Guard G × String) → List (List Char) → Prop
  | [], [] => True
  | (g, _) :: hs, v :: vs => g.Accepts v ∧ AllAccepted hs vs
  | _, _ => False

/-- The values as read back, one per hole. -/
def normalizeAll : List (Guard G × String) → List (List Char) → List (List Char)
  | (g, _) :: hs, v :: vs => g.normalize v :: normalizeAll hs vs
  | _, _ => []

/-- Every guard is proved safe in the sub-mode the analysis found for its hole. -/
def guardsSafe : List G.C.S → List (Guard G × String) → Bool
  | [], [] => true
  | s0 :: ss, (g, _) :: hs => g.safeAt s0 && guardsSafe ss hs
  | _, _ => false

theorem holesOk_of_safe :
    ∀ (ss : List G.C.S) (hs : List (Guard G × String)) (vs : List (List Char)),
    guardsSafe ss hs = true → AllAccepted hs vs →
    HolesOk G.C ss (hs.map fun (g, part) => (g.encode, part.toList)) vs (normalizeAll hs vs)
  | [], [], [], _, _ => trivial
  | s0 :: ss, (g, _) :: hs, v :: vs, hsafe, ⟨hv, hrest⟩ => by
    simp only [guardsSafe, Bool.and_eq_true] at hsafe
    exact ⟨g.encOk_of_safeAt hsafe.1 hv, holesOk_of_safe ss hs vs hsafe.2 hrest⟩
  | [], [], _ :: _, _, h => by simp [AllAccepted] at h
  | [], _ :: _, _, h, _ => by simp [guardsSafe] at h
  | _ :: _, [], _, h, _ => by simp [guardsSafe] at h
  | _ :: _, _ :: _, [], _, h => by simp [AllAccepted] at h

/-- A concrete counterexample. -/
structure Counterexample (G : Lang) where
  hole : Nat
  value : List Char
  query : List Char
  outcome : Except G.L.Err (List G.L.Tok)
  expected : List G.L.Tok

/-- The verdict on a site. -/
inductive Verdict (G : Lang) where
  | proved (skeleton : List (SkelTok G.C))
  | counterexample (cx : Counterexample G)
  | notProved (reason : String)

def describeSiteError : SiteError (L := G.L) → String
  | .lex e => s!"the constant text cannot be lexed: {G.errText e}"
  | .holeContext i msg => s!"hole {i}: {msg}"
  | .afterHole i msg => s!"after hole {i}: {msg}"

def lexedTo (r : Except G.L.Err (List G.L.Tok)) (expected : List G.L.Tok) : Bool :=
  match r with
  | .ok toks => decide (toks = expected)
  | .error _ => false

def showsInjection (r : Except G.L.Err (List G.L.Tok)) : Bool :=
  match r with
  | .ok toks => toks.any G.marker
  | .error _ => false

/-- Values to try on hole `i` in sub-mode `s0`: the language's attacks, the empty value,
and for a table the character it does not write safely. -/
def attackValues (g : Guard G) (s0 : G.C.S) : List (List Char) :=
  let viol : List (List Char) :=
    match g with
    | .table t => ((G.C.tableViolation s0 t).map fun c => [[c], ['x', c, 'x']]).getD []
    | _ => []
  G.attacks.map String.toList ++ viol ++ [[]]

/-- Try the attacks on hole `i`, with harmless values in the other holes. -/
def findCounterexample (s : Spec G) (skel : List (SkelTok G.C)) (i : Nat) (s0 : G.C.S) :
    Option (Counterexample G) :=
  let samples := s.holes.map fun _ => G.sample.toList
  let attacks := (s.holes[i]?.map fun h => attackValues h.1 s0).getD []
  let found := attacks.filterMap fun a =>
    let vals := samples.set i a
    let query := s.toSite.render vals
    let outcome := lexList G.L query
    let expected := fill skel (normalizeAll s.holes vals)
    if lexedTo outcome expected then none
    else some (⟨i, a, query, outcome, expected⟩ : Counterexample G)
  match found.find? (fun cx => showsInjection cx.outcome && !cx.expected.any G.marker) with
  | some cx => some cx
  | none => found.head?

/-- The first hole whose guard is not proved safe, with its sub-mode. -/
def firstUnsafe : List G.C.S → List (Guard G × String) → Nat → Option (Nat × G.C.S)
  | s0 :: ss, (g, _) :: hs, i => if g.safeAt s0 then firstUnsafe ss hs (i + 1) else some (i, s0)
  | _, _, _ => none

/-- The verdict on a site. -/
def verdict (s : Spec G) : Verdict G :=
  match analyze G.C s.toSite with
  | .error e => .notProved (describeSiteError e)
  | .ok skel =>
    if guardsSafe (holeModes skel) s.holes then .proved skel
    else
      match firstUnsafe (holeModes skel) s.holes 0 with
      | none => .notProved "the holes do not match the template"
      | some (i, s0) =>
        match findCounterexample s skel i s0 with
        | some cx => .counterexample cx
        | none => .notProved s!"hole {i}: the guard is not proved safe here, and no counterexample was found"

/-- **A `proved` verdict means syntactic confinement**: for all values the guards let
through, the text lexes to exactly the skeleton with each hole filled by its value as
read back (`normalizeAll`: the value itself, unless a lossy table replaced some of its
characters). -/
theorem verdict_sound {s : Spec G} {skel : List (SkelTok G.C)} (h : s.verdict = .proved skel)
    {vals : List (List Char)} (hv : AllAccepted s.holes vals) :
    lexList G.L (s.toSite.render vals) = .ok (fill skel (normalizeAll s.holes vals)) := by
  unfold verdict at h
  split at h
  · contradiction
  · rename_i skel' hskel
    split at h
    · rename_i hsafe
      simp only [Verdict.proved.injEq] at h
      subst h
      exact analyze_sound hskel (holesOk_of_safe _ _ vals hsafe hv)
    · split at h
      · contradiction
      · split at h <;> contradiction

end Spec

end LangSec.Core
