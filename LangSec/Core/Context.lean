import LangSec.Core.Lexer
import LangSec.Encoder.Table

/-!
# Contexts: where a value may go

A `Context` describes the places of a lexer where a hole's value may go, such as
a string literal in SQL, a word of a shell command, or a quoted attribute value
in HTML. While the lexer is in such a place, its mode is `toMode s f acc`:

* `s : S`, the sub-mode, for example "inside single quotes";
* `f : F`, a frame the value cannot change, for example the attribute's name;
* `acc`, the decoded content so far (reversed).

`sub` is the lexer inside the context, without the accumulator: it says how one
character moves the sub-mode and what it adds to the content, or `none` if the
character leaves the context or fails. `sub_ok` ties it to the lexer. Because
`sub` does not see the content, an encoder can be checked against it by
evaluation, and the constant text after a hole can be followed without knowing
the value (`walk`).

`leave` says how the content ends: the lexer emits `tok f content`, then either
consumes the character (`Leave.consume`) or lexes it again from another mode
(`Leave.reprocess`).

## Safety of a hole

`EncOk C s0 enc v`: writing `enc v` in sub-mode `s0` adds exactly `v` to the
content and ends in sub-mode `after s0`, for every frame, accumulator and earlier
tokens. That is the confinement property of one value; `Core/Site.lean` lifts it
to a whole template.

Two kinds of guards are checked by evaluation here:

* `Table.checkAt C s0 t`: a replacement table (`LangSec.Encoder.Table`) is safe in
  sub-mode `s0`. Proved once, for every table and every context, by
  `Table.encOk_of_checkAt`;
* `charsetOk C s0 allowed`: a validator that accepts only non-empty values made
  of `allowed` characters is safe in `s0` (`encOk_of_charset`).
-/

namespace LangSec.Core

open LangSec.Encoder Lexer

/-- How the lexer goes on when the content of a context ends. -/
inductive Leave (L : Lexer) (F : Type) where
  /-- The character ends the content and is consumed; the lexer continues in `k f`. -/
  | consume (k : F → L.Mode)
  /-- The content ends before the character, which is lexed again from `k f`. -/
  | reprocess (k : F → L.Mode)

/-- The places of a lexer where a value may go. See the module doc. -/
structure Context (L : Lexer) where
  S : Type
  sEq : DecidableEq S
  F : Type
  toMode : S → F → List Char → L.Mode
  /-- The token the content becomes when it ends in sub-mode `s`. -/
  tok : S → F → List Char → L.Tok
  sub : S → Char → Option (S × List Char)
  sub_ok : ∀ {s c s' δ}, sub s c = some (s', δ) → ∀ f acc,
    L.step (toMode s f acc) c = .ok ([], toMode s' f (δ ++ acc))
  leave : S → Char → Option (Leave L F)
  leave_consume : ∀ {s c k}, leave s c = some (.consume k) → ∀ f acc,
    L.step (toMode s f acc) c = .ok ([tok s f acc.reverse], k f)
  leave_reprocess : ∀ {s c k}, leave s c = some (.reprocess k) → ∀ f acc,
    L.step (toMode s f acc) c = emitThen [tok s f acc.reverse] (L.step (k f) c)
  /-- Sub-modes in which the input may end: the content becomes a token. -/
  final : S → Bool
  final_ok : ∀ {s}, final s = true → ∀ f acc,
    L.finish (toMode s f acc) = .ok [tok s f acc.reverse]
  /-- Whether a mode is a place for a value, and if so its sub-mode, frame and content.
  The error explains why not. -/
  recognize : L.Mode → Except String (S × F × List Char)
  recognize_ok : ∀ {m s f A}, recognize m = .ok (s, f, A) → m = toMode s f A
  /-- The characters a value can contain at all. -/
  valid : Char → Bool
  /-- Sub-modes in which a value may start. -/
  holeCtx : S → Bool
  /-- The sub-mode after a plain character. -/
  after : S → S
  after_after : ∀ s, after (after s) = after s
  /-- The characters that are not plain in a sub-mode. -/
  specials : S → List Char
  plain : ∀ {s c}, holeCtx s = true → valid c = true → c ∉ specials s →
    sub s c = some (after s, [c])

namespace Context

variable {L : Lexer} (C : Context L)

instance : DecidableEq C.S := C.sEq

/-- Run `sub` over a list of characters: the final sub-mode and the content added
(reversed), or `none` if the characters leave the context. -/
def subRun : C.S → List Char → Option (C.S × List Char)
  | s, [] => some (s, [])
  | s, c :: cs =>
    match C.sub s c with
    | none => none
    | some (s', δ) =>
      match subRun s' cs with
      | none => none
      | some (s'', out) => some (s'', out ++ δ)

variable {C}

theorem run_of_subRun :
    ∀ {cs : List Char} {s s' : C.S} {out : List Char},
    C.subRun s cs = some (s', out) → ∀ (T : List L.Tok) (f : C.F) (acc : List Char),
    run L ⟨T, C.toMode s f acc⟩ cs = .ok ⟨T, C.toMode s' f (out ++ acc)⟩ := by
  intro cs
  induction cs with
  | nil =>
    intro s s' out h T f acc
    simp only [subRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | cons c cs ih =>
    intro s s' out h T f acc
    simp only [subRun] at h
    split at h
    · contradiction
    · rename_i s₁ δ hs
      split at h
      · contradiction
      · rename_i s₂ out₂ hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [run, C.sub_ok hs f acc, List.nil_append]
        rw [ih hr T f (δ ++ acc), List.append_assoc]

variable (C)

/-- Writing `enc v` in sub-mode `s0` adds exactly `w` to the content and ends in sub-mode
`after s0`. `w` is `v`, or `v` with the replacements a lossy encoder makes. -/
def EncOkAs (s0 : C.S) (enc : List Char → List Char) (v w : List Char) : Prop :=
  ∀ (T : List L.Tok) (f : C.F) (acc : List Char),
    run L ⟨T, C.toMode s0 f acc⟩ (enc v) = .ok ⟨T, C.toMode (C.after s0) f (w.reverse ++ acc)⟩

/-- Writing `enc v` in sub-mode `s0` adds exactly `v` to the content and ends in sub-mode
`after s0`. -/
def EncOk (s0 : C.S) (enc : List Char → List Char) (v : List Char) : Prop :=
  C.EncOkAs s0 enc v v

/-- Every character of `v` can occur in a value. -/
def ValidValue (v : List Char) : Prop := ∀ c ∈ v, C.valid c = true

/-! ## Following constant text after a hole -/

/-- How the constant text after a hole continues the token. -/
inductive WalkResult where
  /-- The text ends inside the token, in a sub-mode where the input may end. -/
  | atEnd (s : C.S) (out : List Char)
  /-- The text ends inside the token, in a sub-mode where the input may not end. -/
  | inside (out : List Char)
  /-- The token ends at `c`, in sub-mode `s`; `cs` follows. -/
  | left (s : C.S) (out : List Char) (l : Leave L C.F) (c : Char) (cs : List Char)
  /-- The text cannot be lexed inside the token. -/
  | fail

/-- Follow constant text from sub-mode `s`, with the content added so far in `out`
(reversed). -/
def walk : C.S → List Char → List Char → C.WalkResult
  | s, [], out => if C.final s then .atEnd s out else .inside out
  | s, c :: cs, out =>
    match C.leave s c with
    | some l => .left s out l c cs
    | none =>
      match C.sub s c with
      | none => .fail
      | some (s', δ) => walk s' cs (δ ++ out)

variable {C}

theorem walk_atEnd :
    ∀ {P : List Char} {s s' : C.S} {acc out : List Char},
    C.walk s P acc = .atEnd s' out → C.final s' = true ∧
    ∀ (T : List L.Tok) (f : C.F) (A : List Char),
    run L ⟨T, C.toMode s f (acc ++ A)⟩ P = .ok ⟨T, C.toMode s' f (out ++ A)⟩ := by
  intro P
  induction P with
  | nil =>
    intro s s' acc out h
    simp only [walk] at h
    split at h
    · rename_i hf
      simp only [WalkResult.atEnd.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hf, fun _ _ _ => rfl⟩
    · contradiction
  | cons c cs ih =>
    intro s s' acc out h
    simp only [walk] at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i s₁ δ hs
        refine ⟨(ih h).1, fun T f A => ?_⟩
        simp only [run, C.sub_ok hs f (acc ++ A), List.nil_append]
        rw [← List.append_assoc]
        exact (ih h).2 T f A

theorem walk_left :
    ∀ {P : List Char} {s s' : C.S} {acc out : List Char} {l : Leave L C.F} {c : Char}
      {cs : List Char},
    C.walk s P acc = .left s' out l c cs → ∀ (T : List L.Tok) (f : C.F) (A : List Char),
    run L ⟨T, C.toMode s f (acc ++ A)⟩ P =
      match l with
      | .consume k => run L ⟨C.tok s' f (out ++ A).reverse :: T, k f⟩ cs
      | .reprocess k => run L ⟨C.tok s' f (out ++ A).reverse :: T, k f⟩ (c :: cs) := by
  intro P
  induction P with
  | nil =>
    intro s s' acc out l c cs h
    simp only [walk] at h
    split at h <;> contradiction
  | cons c' cs' ih =>
    intro s s' acc out l c cs h T f A
    simp only [walk] at h
    split at h
    · rename_i l' hl
      simp only [WalkResult.left.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      cases l' with
      | consume k =>
        simp only [run, C.leave_consume hl f (acc ++ A)]
        rfl
      | reprocess k =>
        exact run_emitThen (C.leave_reprocess hl f (acc ++ A)) T cs'
    · split at h
      · contradiction
      · rename_i s₁ δ hs
        simp only [run, C.sub_ok hs f (acc ++ A), List.nil_append]
        rw [← List.append_assoc]
        exact ih h T f A

/-! ## Guards checked by evaluation -/

variable (C)

/-- The characters a table check has to look at in sub-mode `s0`. -/
def tableChars (s0 : C.S) (t : Table) : List Char :=
  C.specials s0 ++ t.entries.map Prod.fst ++ t.subst.map Prod.fst

/-- Every character of `t` is read back as itself (or as its `subst` replacement),
staying in `s0`. -/
def tableCharOk (s0 : C.S) (t : Table) (c : Char) : Bool :=
  !C.valid c || decide (C.subRun s0 (t.apply c) = some (s0, [t.readAs c]))

/-- `t` is a safe encoder in sub-mode `s0`. Decidable by evaluation. -/
def tableCheckAt (s0 : C.S) (t : Table) : Bool :=
  C.holeCtx s0 && decide (C.after s0 = s0) && (C.tableChars s0 t).all (C.tableCharOk s0 t)

/-- A character the table does not write so that it is read back as itself in `s0`. -/
def tableViolation (s0 : C.S) (t : Table) : Option Char :=
  (C.tableChars s0 t).find? fun c => !C.tableCharOk s0 t c

variable {C}

theorem table_charSafe {s0 : C.S} {t : Table} (h : C.tableCheckAt s0 t = true) {c : Char}
    (hv : C.valid c = true) : C.subRun s0 (t.apply c) = some (s0, [t.readAs c]) := by
  simp only [tableCheckAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hctx, hafter⟩, hall⟩ := h
  by_cases hc : c ∈ C.tableChars s0 t
  · have hok := List.all_eq_true.mp hall c hc
    simp only [tableCharOk, hv, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hok
    exact hok
  · simp only [tableChars, List.mem_append, not_or] at hc
    obtain ⟨⟨hs, he⟩, hsub⟩ := hc
    have happly : t.apply c = [c] := by simp [Table.apply, lookupEntry_eq_none he]
    rw [happly, Table.readAs_of_not_mem hsub]
    simp only [subRun, C.plain hctx hv hs, hafter, List.nil_append]

/-- **Every table that passes `tableCheckAt` is a safe encoder in `s0`**, for every valid
value: the value is read back with the table's `subst` replacements made. -/
theorem encOkAs_of_tableCheckAt {s0 : C.S} {t : Table} (h : C.tableCheckAt s0 t = true) :
    ∀ v, C.ValidValue v → C.EncOkAs s0 t.encode v (t.normalize v) := by
  have hafter : C.after s0 = s0 := by
    simp only [tableCheckAt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  intro v hv
  induction v with
  | nil => intro T f acc; simp only [Table.encode, Table.normalize, List.flatMap_nil, List.map_nil, hafter]; rfl
  | cons c v ih =>
    intro T f acc
    have hc : C.valid c = true := hv c (List.mem_cons_self ..)
    have hrest : C.ValidValue v := fun x hx => hv x (List.mem_cons_of_mem _ hx)
    show run L ⟨T, C.toMode s0 f acc⟩ (t.apply c ++ t.encode v) = _
    rw [run_append, run_of_subRun (table_charSafe h hc) T f acc]
    show run L ⟨T, C.toMode s0 f ([t.readAs c] ++ acc)⟩ (t.encode v) = _
    rw [ih hrest T f ([t.readAs c] ++ acc)]
    simp [Table.normalize]

/-- A table without `subst` entries that passes `tableCheckAt` writes every valid value
exactly. -/
theorem encOk_of_tableCheckAt {s0 : C.S} {t : Table} (h : C.tableCheckAt s0 t = true)
    (hsub : t.subst = []) : ∀ v, C.ValidValue v → C.EncOk s0 t.encode v := by
  intro v hv
  have hn : t.normalize v = v := by
    have : t.readAs = id := funext fun c => Table.readAs_of_not_mem (by simp [hsub])
    simp [Table.normalize, this]
  have := encOkAs_of_tableCheckAt h v hv
  rw [hn] at this
  exact this

variable (C)

/-- A validator that accepts only non-empty values of `allowed` characters is safe in
`s0`. Decidable by evaluation. -/
def charsetOk (s0 : C.S) (allowed : List Char) : Bool :=
  C.holeCtx s0 && C.holeCtx (C.after s0) &&
    allowed.all fun c => C.valid c && decide (c ∉ C.specials s0) &&
      decide (c ∉ C.specials (C.after s0))

/-- The values a charset validator accepts. -/
def CharsetAccepts (_C : Context L) (allowed : List Char) (v : List Char) : Prop :=
  v ≠ [] ∧ ∀ c ∈ v, c ∈ allowed

variable {C}

theorem subRun_plain {s : C.S} {allowed : List Char} (hs : C.holeCtx s = true)
    (hafter : C.after s = s)
    (hok : ∀ c ∈ allowed, C.valid c = true ∧ c ∉ C.specials s) :
    ∀ v : List Char, (∀ c ∈ v, c ∈ allowed) → C.subRun s v = some (s, v.reverse)
  | [], _ => rfl
  | c :: v, hv => by
    have h1 := hok c (hv c (List.mem_cons_self ..))
    have ih := subRun_plain hs hafter hok v (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    simp only [subRun, C.plain hs h1.1 h1.2, hafter, ih, List.reverse_cons]

theorem encOk_of_charset {s0 : C.S} {allowed : List Char} (h : C.charsetOk s0 allowed = true) :
    ∀ v, C.CharsetAccepts allowed v → C.EncOk s0 id v := by
  simp only [charsetOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, hall⟩ := h
  intro v ⟨hne, hv⟩ T f acc
  match v, hne, hv with
  | c :: cs, _, hv =>
    have hc := hall c (hv c (List.mem_cons_self ..))
    have hrest : C.subRun (C.after s0) cs = some (C.after s0, cs.reverse) :=
      subRun_plain h1 (C.after_after s0)
        (fun x hx => ⟨(hall x hx).1.1, (hall x hx).2⟩) cs
        (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    have hrun : C.subRun s0 (c :: cs) = some (C.after s0, (c :: cs).reverse) := by
      simp only [subRun, C.plain h0 hc.1.1 hc.1.2, hrest, List.reverse_cons]
    exact run_of_subRun hrun T f acc

end Context

end LangSec.Core
