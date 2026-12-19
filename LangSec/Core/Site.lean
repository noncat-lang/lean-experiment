import LangSec.Core.Context

/-!
# Generic sites

A site is a template: a constant prefix, then holes, each written with an
encoder and followed by a constant part. This is the generic version of
`LangSec/Site.lean`, for any lexer with a `Context`.

`analyze C site` lexes the constant parts and works out each hole's place
itself: the lexer must be in a place `C.recognize` accepts. The constant text
after the hole must continue the same token (`walk`) until the token ends, or
the input ends. One hole per token.

On success the analysis returns the skeleton: the constant tokens, and for each
hole its sub-mode, its frame, and the constant content before and after the
value in its token.

`analyze_sound`: if every hole's value is written safely for the sub-mode the
analysis found (`Context.EncOkAs`), the template lexes to exactly the skeleton with
each hole filled by its value, as read back (the value itself, unless a lossy
encoder replaced some of its characters).
-/

namespace LangSec.Core

open Lexer

variable {L : Lexer} (C : Context L)

/-- A template: a constant prefix, then holes, each with its encoder and followed by a
constant part. -/
structure Site where
  pre : List Char
  holes : List ((List Char → List Char) × List Char)

/-- The text for the given values, one per hole. -/
def renderRest : List ((List Char → List Char) × List Char) → List (List Char) → List Char
  | (enc, part) :: hs, v :: vs => enc v ++ part ++ renderRest hs vs
  | _, _ => []

def Site.render (s : Site) (vals : List (List Char)) : List Char :=
  s.pre ++ renderRest s.holes vals

/-- A token of the skeleton: a constant token, or the token that holds a hole's value,
with the hole's sub-mode, the sub-mode where the token ends, the frame, and the constant
content around the value. -/
inductive SkelTok where
  | tok (t : L.Tok)
  | hole (s0 sEnd : C.S) (f : C.F) (pre post : List Char)

variable {C}

/-- Fill the holes of a skeleton with values, in order. -/
def fill : List (SkelTok C) → List (List Char) → List L.Tok
  | [], _ => []
  | .tok t :: s, vs => t :: fill s vs
  | .hole _ sEnd f pre post :: s, v :: vs => C.tok sEnd f (pre ++ v ++ post) :: fill s vs
  | .hole .. :: s, [] => fill s []

/-- The sub-modes of the holes, in order. -/
def holeModes : List (SkelTok C) → List C.S
  | [] => []
  | .tok _ :: s => holeModes s
  | .hole s0 .. :: s => s0 :: holeModes s

theorem fill_tokens (l : List L.Tok) (S : List (SkelTok C)) (vs : List (List Char)) :
    fill (l.map .tok ++ S) vs = l ++ fill S vs := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [fill, ih]

theorem holeModes_map (l : List L.Tok) : holeModes (C := C) (l.map .tok) = [] := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [holeModes, ih]

theorem holeModes_tokens (l : List L.Tok) (S : List (SkelTok C)) :
    holeModes (l.map .tok ++ S) = holeModes S := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [holeModes, ih]

variable (C)

/-- Every hole's value `v` is written safely for its sub-mode, and read back as `w`. -/
def HolesOk : List C.S → List ((List Char → List Char) × List Char) → List (List Char) →
    List (List Char) → Prop
  | [], [], [], [] => True
  | s0 :: ss, (enc, _) :: hs, v :: vs, w :: ws => C.EncOkAs s0 enc v w ∧ HolesOk ss hs vs ws
  | _, _, _, _ => False

/-- Why the analysis rejects a site. Holes are numbered from 0. -/
inductive SiteError where
  | lex (e : L.Err)
  | holeContext (i : Nat) (msg : String)
  | afterHole (i : Nat) (msg : String)

/-- Continue the skeleton with a hole, the constant tokens `s.toks` after it, and `r`. -/
def continueWith {C : Context L} (h : SkelTok C) (s : L.State)
    (r : Except (SiteError (L := L)) (List (SkelTok C))) :
    Except (SiteError (L := L)) (List (SkelTok C)) :=
  match r with
  | .ok S => .ok (h :: s.toks.reverse.map .tok ++ S)
  | .error e => .error e

/-- Analyse the holes from number `i` on, with the lexer in mode `m`. -/
def analyzeRest (i : Nat) (m : L.Mode) :
    List ((List Char → List Char) × List Char) → Except (SiteError (L := L)) (List (SkelTok C))
  | [] =>
    match L.finish m with
    | .ok e => .ok (e.reverse.map .tok)
    | .error x => .error (.lex x)
  | (_, part) :: rest =>
    match C.recognize m with
    | .error msg => .error (.holeContext i msg)
    | .ok (s0, f, A) =>
      match C.walk (C.after s0) part [] with
      | .atEnd sEnd out =>
        if rest = [] then .ok [.hole s0 sEnd f A.reverse out.reverse]
        else .error (.afterHole i "the next hole follows in the same token (one hole per token)")
      | .inside _ =>
        .error (.afterHole i "the token is not closed before the next hole or the end (one hole per token)")
      | .fail => .error (.afterHole i "the text after the hole cannot be lexed inside the token")
      | .left sEnd out (.consume k) _ cs =>
        match run L ⟨[], k f⟩ cs with
        | .error x => .error (.lex x)
        | .ok st =>
          continueWith (.hole s0 sEnd f A.reverse out.reverse) st (analyzeRest (i + 1) st.mode rest)
      | .left sEnd out (.reprocess k) c cs =>
        match run L ⟨[], k f⟩ (c :: cs) with
        | .error x => .error (.lex x)
        | .ok st =>
          continueWith (.hole s0 sEnd f A.reverse out.reverse) st (analyzeRest (i + 1) st.mode rest)

/-- Analyse a site. -/
def analyze (s : Site) : Except (SiteError (L := L)) (List (SkelTok C)) :=
  match run L ⟨[], L.init⟩ s.pre with
  | .error x => .error (.lex x)
  | .ok st =>
    match analyzeRest C 0 st.mode s.holes with
    | .ok S => .ok (st.toks.reverse.map .tok ++ S)
    | .error e => .error e

/-! ## Soundness -/

variable {C}

/-- The step after the hole's token: the rest of the template from the lexer state after
the constant tokens that follow the token. -/
theorem continue_sound {s0 sEnd : C.S} {f : C.F} {pre post : List Char} {st : L.State}
    {rest : List ((List Char → List Char) × List Char)} {S' : List (SkelTok C)}
    {w : List Char} {vs ws : List (List Char)} (T : List L.Tok)
    (ih : ∀ T : List L.Tok,
      (match run L ⟨T, st.mode⟩ (renderRest rest vs) with
        | .ok s => finishState L s
        | .error e => .error e) = .ok (T.reverse ++ fill S' ws)) :
    (match run L ⟨st.toks ++ C.tok sEnd f (pre ++ w ++ post) :: T, st.mode⟩ (renderRest rest vs) with
      | .ok s => finishState L s
      | .error e => .error e) =
      .ok (T.reverse ++ fill (.hole s0 sEnd f pre post :: st.toks.reverse.map .tok ++ S') (w :: ws)) := by
  rw [ih]
  simp [fill]
  rw [← List.map_reverse, fill_tokens]

theorem analyzeRest_sound :
    ∀ (hs : List ((List Char → List Char) × List Char)) (i : Nat) (m : L.Mode)
      (S : List (SkelTok C)) (vs ws : List (List Char)),
    analyzeRest C i m hs = .ok S → HolesOk C (holeModes S) hs vs ws → ∀ T : List L.Tok,
    (match run L ⟨T, m⟩ (renderRest hs vs) with
      | .ok s => finishState L s
      | .error e => .error e) = .ok (T.reverse ++ fill S ws)
  | [], i, m, S, vs, ws, h, hg, T => by
    simp only [analyzeRest] at h
    split at h
    · rename_i e he
      simp only [Except.ok.injEq] at h
      subst h
      rw [holeModes_map] at hg
      match vs, ws, hg with
      | [], [], _ =>
        simp only [renderRest, run, finishState, he, List.reverse_append]
        have := fill_tokens (C := C) e.reverse [] []
        simp only [List.append_nil] at this
        rw [this]
        simp [fill]
    · contradiction
  | (enc, part) :: hs, i, m, S, vs, ws, h, hg, T => by
    simp only [analyzeRest] at h
    split at h
    · contradiction
    · rename_i s0 f A hrec
      have hm := C.recognize_ok hrec
      subst hm
      -- The hole's token is first in `S`, so its sub-mode is the first in `holeModes S`.
      have hfirst : ∀ (sEnd : C.S) (pre post : List Char) (S' : List (SkelTok C)),
          S = .hole s0 sEnd f pre post :: S' →
          ∃ v vs' w ws', vs = v :: vs' ∧ ws = w :: ws' ∧ C.EncOkAs s0 enc v w ∧
            HolesOk C (holeModes S') hs vs' ws' := by
        intro sEnd pre post S' hS
        subst hS
        match vs, ws, hg with
        | v :: vs', w :: ws', ⟨hv, hrest⟩ => exact ⟨v, vs', w, ws', rfl, rfl, hv, hrest⟩
      split at h
    -- The token ends at the end of the input.
      · rename_i s' out hw
        split at h
        · rename_i hrest
          subst hrest
          simp only [Except.ok.injEq] at h
          obtain ⟨v, vs', w, ws', rfl, rfl, hv, hrest⟩ := hfirst _ _ _ [] h.symm
          subst h
          match vs', ws', hrest with
          | [], [], _ =>
            obtain ⟨hfin, hrun⟩ := Context.walk_atEnd hw
            simp only [renderRest, List.append_nil]
            rw [run_append, hv T f A]
            simp only
            have := hrun T f (w.reverse ++ A)
            simp only [List.nil_append] at this
            rw [this]
            simp [finishState, C.final_ok hfin, fill]
        · contradiction
      · contradiction
      · contradiction
      -- The token ends, and the character that ends it is consumed.
      · rename_i sEnd out k c cs hw
        split at h
        · contradiction
        · rename_i st hst
          unfold continueWith at h
          split at h
          · rename_i S' hS'
            simp only [Except.ok.injEq] at h
            obtain ⟨v, vs', w, ws', rfl, rfl, hv, hrest⟩ := hfirst _ _ _ _ h.symm
            subst h
            simp only [List.append_eq, holeModes_tokens] at hrest
            simp only [renderRest]
            rw [List.append_assoc, run_append, hv T f A]
            simp only
            rw [run_append]
            have := Context.walk_left hw T f (w.reverse ++ A)
            simp only [List.nil_append] at this
            rw [this, run_toks hst]
            simp only [List.reverse_append, List.reverse_reverse]
            exact continue_sound T (analyzeRest_sound hs (i + 1) st.mode S' vs' ws' hS' hrest)
          · contradiction
      -- The token ends before the character, which is lexed again.
      · rename_i sEnd out k c cs hw
        split at h
        · contradiction
        · rename_i st hst
          unfold continueWith at h
          split at h
          · rename_i S' hS'
            simp only [Except.ok.injEq] at h
            obtain ⟨v, vs', w, ws', rfl, rfl, hv, hrest⟩ := hfirst _ _ _ _ h.symm
            subst h
            simp only [List.append_eq, holeModes_tokens] at hrest
            simp only [renderRest]
            rw [List.append_assoc, run_append, hv T f A]
            simp only
            rw [run_append]
            have := Context.walk_left hw T f (w.reverse ++ A)
            simp only [List.nil_append] at this
            rw [this, run_toks hst]
            simp only [List.reverse_append, List.reverse_reverse]
            exact continue_sound T (analyzeRest_sound hs (i + 1) st.mode S' vs' ws' hS' hrest)
          · contradiction

/-- **Syntactic confinement for a site.** If the analysis succeeds and every hole's value
is written safely for the sub-mode the analysis found, the text lexes to exactly the
skeleton, with each hole filled by its value as read back. -/
theorem analyze_sound {s : Site} {skel : List (SkelTok C)} (h : analyze C s = .ok skel)
    {vals reads : List (List Char)} (hg : HolesOk C (holeModes skel) s.holes vals reads) :
    lexList L (s.render vals) = .ok (fill skel reads) := by
  unfold analyze at h
  unfold lexList Site.render
  rw [run_append]
  split at h
  · contradiction
  · rename_i st hst
    rw [hst]
    simp only
    split at h
    · rename_i S hS
      simp only [Except.ok.injEq] at h
      subst h
      rw [holeModes_tokens] at hg
      have := analyzeRest_sound s.holes 0 st.mode S vals reads hS hg st.toks
      rw [fill_tokens, ← this]
      rfl
    · contradiction

end LangSec.Core
