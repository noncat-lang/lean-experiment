import LangSec.Sql.StringLit

/-!
# Replacement-table encoders

A `Table` maps some characters to replacement texts. Every other character is
written as itself. This covers most real-world SQL escapers.

`Table.check d q t` decides whether `t` is a safe encoder for string literals
delimited by `q` in dialect `d`. It only has to look at finitely many characters:

* the characters that are special inside the literal (`Table.specials`: the
  quote, and the backslash in MySQL), and
* the characters the table has an entry for.

For each of them it runs the string-literal model on the replacement and checks
that the lexer stays inside the literal and reads back exactly that character.
Every other character is written as itself and is not special, so it is safe.

`Table.stringSafe` proves this once, for every table: `check` implies
`StringSafe`. A concrete table therefore needs no proof of its own, only
`check d q t = true`, which `decide` evaluates. If the check fails,
`Table.violation` names a character whose encoding is not read back as itself:
that is the start of a counterexample.
-/

namespace LangSec.Encoder

open LangSec.Sql

/-- A replacement table: `(c, r)` means "write `c` as `r`". If a character has several
entries, the first one counts. Characters without an entry are written as themselves.

`subst` lists characters the encoder deliberately replaces rather than escapes:
`(c, d)` means the output is meant to be read back as `d`, not `c`, as when the OWASP
Java Encoder writes a space for a control character. Such an encoder loses
information but changes no structure. The generic checks (`Core.Context.tableCheckAt`)
then prove that the value is read back with these replacements made; the SQL checks
ignore `subst` and require every character to be read back as itself. -/
structure Table where
  entries : List (Char × List Char)
  subst : List (Char × Char) := []
  deriving Repr, DecidableEq

/-- The first entry for `c`, if any. -/
def lookupEntry : List (Char × List Char) → Char → Option (List Char)
  | [], _ => none
  | (k, r) :: es, c => if k = c then some r else lookupEntry es c

theorem lookupEntry_eq_none {es : List (Char × List Char)} {c : Char}
    (h : c ∉ es.map Prod.fst) : lookupEntry es c = none := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨k, r⟩ := e
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hk : k ≠ c := fun hkc => h.1 hkc.symm
    simp only [lookupEntry, hk, ite_false]
    exact ih h.2

namespace Table

/-- How `t` writes the character `c`. -/
def apply (t : Table) (c : Char) : List Char := (lookupEntry t.entries c).getD [c]

/-- How `t` writes a value. -/
def encode (t : Table) (v : List Char) : List Char := v.flatMap t.apply

/-- Build a table from strings, for readability: `ofStrings [('\'', "''")]`. -/
def ofStrings (es : List (Char × String)) : Table := { entries := es.map fun (c, r) => (c, r.toList) }

/-- The character `c` is meant to be read back as: its `subst` entry, or `c`. -/
def readAs (t : Table) (c : Char) : Char := ((t.subst.find? (·.1 == c)).map (·.2)).getD c

theorem readAs_of_not_mem {t : Table} {c : Char} (h : c ∉ t.subst.map Prod.fst) :
    t.readAs c = c := by
  have : t.subst.find? (·.1 == c) = none := by
    rw [List.find?_eq_none]
    intro x hx hxc
    exact h (List.mem_map.mpr ⟨x, hx, by simpa using hxc⟩)
  simp [readAs, this]

/-- The value as it is meant to be read back: `v` with the `subst` replacements made. -/
def normalize (t : Table) (v : List Char) : List Char := v.map t.readAs

/-- The characters that cannot be written as themselves inside a literal delimited by `q`. -/
def specials (d : Dialect) (q : Char) : List Char :=
  match d with
  | .postgres => [q]
  | .mysql => [q, '\\']

/-- The characters `check` has to look at. -/
def checkedChars (d : Dialect) (q : Char) (t : Table) : List Char :=
  specials d q ++ t.entries.map Prod.fst

/-- `c` is written so that the lexer stays inside the literal and reads back `c`.
Characters that cannot occur in a value (NUL in PostgreSQL) are exempt. -/
def charOk (d : Dialect) (q : Char) (t : Table) (c : Char) : Bool :=
  !d.validChar c || decide (strRun d q .body (t.apply c) = some (.body, [c]))

/-- The check for a table: every character it has to look at is `charOk`. -/
def check (d : Dialect) (q : Char) (t : Table) : Bool :=
  (checkedChars d q t).all (charOk d q t)

/-- A character whose encoding breaks the literal or is not read back as itself. -/
def violation (d : Dialect) (q : Char) (t : Table) : Option Char :=
  (checkedChars d q t).find? fun c => !charOk d q t c

/-- A character that is not special and has no entry is written as itself, which is safe. -/
theorem strRun_plain {d : Dialect} {q c : Char} (hq : c ≠ q)
    (hb : d = .mysql → c ≠ '\\') (hv : d.validChar c = true) :
    strRun d q .body [c] = some (.body, [c]) := by
  cases d with
  | postgres =>
    have h0 : c ≠ '\x00' := by simpa [Dialect.validChar] using hv
    simp [strRun, strStep, hq, h0]
  | mysql =>
    have h1 := hb rfl
    simp [strRun, strStep, hq, h1]

/-- Every valid character is safe under a table that passes the check. -/
theorem charSafe {d : Dialect} {q : Char} {t : Table} (h : check d q t = true) {c : Char}
    (hv : d.validChar c = true) : strRun d q .body (t.apply c) = some (.body, [c]) := by
  by_cases hc : c ∈ checkedChars d q t
  · have hok := List.all_eq_true.mp h c hc
    simp only [charOk, hv, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hok
    exact hok
  · simp only [checkedChars, List.mem_append, not_or] at hc
    obtain ⟨hs, he⟩ := hc
    have happly : t.apply c = [c] := by simp [apply, lookupEntry_eq_none he]
    rw [happly]
    apply strRun_plain
    · intro hcq; apply hs; subst hcq; cases d <;> simp [specials]
    · intro hd hcb; apply hs; subst hd; subst hcb; simp [specials]
    · exact hv

/-- **Main theorem.** Every table that passes the check is a safe encoder: for every
valid value, the lexer stays inside the literal and reads back exactly the value. -/
theorem stringSafe {d : Dialect} {q : Char} {t : Table} (h : check d q t = true) :
    StringSafe d q t.encode := by
  intro v hv
  induction v with
  | nil => intro toks acc; rfl
  | cons c v ih =>
    intro toks acc
    have hc : d.validChar c = true := hv c (List.mem_cons_self ..)
    have hrest : d.validValue v := fun x hx => hv x (List.mem_cons_of_mem _ hx)
    have hrun := run_of_strRun (charSafe h hc) toks acc
    simp only [SMode.toMode] at hrun
    show run d ⟨toks, .str q acc⟩ (t.apply c ++ t.encode v) = _
    rw [run_append, hrun]
    show run d ⟨toks, .str q ([c] ++ acc)⟩ (t.encode v) = _
    rw [ih hrest toks ([c] ++ acc)]
    simp

/-- Round trip for the simplest query `q ++ encode v ++ q`: exactly one string token,
whose content is `v`. -/
theorem lex_quoted {d : Dialect} {q : Char} {t : Table} (hq : q ∈ d.stringQuotes)
    (h : check d q t = true) (v : List Char) (hv : d.validValue v) :
    lexList d ([q] ++ t.encode v ++ [q]) = .ok [.str v] :=
  lex_quoted_of_stringSafe hq (stringSafe h) v hv

end Table

end LangSec.Encoder
