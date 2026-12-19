import LangSec.Shell.Lang

/-!
# Shell encoders

* `shlexQuote`: Python's `shlex.quote`. Safe between words and inside an
  unquoted word (`shlexQuote_none`, `shlexQuote_plain`), proved here once.
* `sqEscape`: the POSIX idiom for a value inside `'...'`: `'` becomes `'\''`.
  A table, so `tableCheckAt` checks it by evaluation.
* `dqEscape`: backslash before `\`, `"`, `$` and `` ` ``, for a value inside
  `"..."`. Also a table.
-/

namespace LangSec.Shell

open LangSec.Core LangSec.Encoder

/-- The characters `shlex.quote` leaves alone: ASCII letters, digits, and `_@%+=:,.` plus
slash and minus (the class `\w@%+=:,.` with slash and minus, under `re.ASCII`). -/
def shlexSafeChars : List Char :=
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_@%+=:,./-".toList

/-- How `shlex.quote` writes a value inside its single quotes: `'` becomes `'"'"'`. -/
def shlexInner : Table := .ofStrings [('\'', "'\"'\"'")]

/-- Python's `shlex.quote`:
```python
if not s: return "''"
if _find_unsafe(s) is None: return s
return "'" + s.replace("'", "'\"'\"'") + "'"
``` -/
def shlexQuote (v : List Char) : List Char :=
  if v = [] then "''".toList
  else if v.all (· ∈ shlexSafeChars) then v
  else '\'' :: (shlexInner.encode v ++ ['\''])

/-- The POSIX idiom for a value inside `'...'`. -/
def sqEscape : Table := .ofStrings [('\'', "'\\''")]

/-- Backslash-escaping for a value inside `"..."`. -/
def dqEscape : Table := .ofStrings [('\\', "\\\\"), ('"', "\\\""), ('$', "\\$"), ('`', "\\`")]

theorem sqEscape_safe : context.tableCheckAt .sq sqEscape = true := by decide
theorem dqEscape_safe : context.tableCheckAt .dq dqEscape = true := by decide

theorem shlexQuote_safe (s0 : WSub) (hs0 : s0 = .none ∨ s0 = .plain) :
    ∀ v, context.ValidValue v → context.EncOk s0 shlexQuote v := by
  intro v hv T f acc
  have hafter : context.after s0 = .plain := by rcases hs0 with rfl | rfl <;> rfl
  unfold shlexQuote
  split
  · rename_i hnil
    subst hnil
    have h : context.subRun s0 "''".toList = some (.plain, []) := by
      rcases hs0 with rfl | rfl <;> rfl
    rw [Context.run_of_subRun h, hafter]
    rfl
  · rename_i hne
    split
    · rename_i hall
      have hcs : context.charsetOk s0 shlexSafeChars = true := by
        rcases hs0 with rfl | rfl <;> decide
      have := Context.encOk_of_charset hcs v
        ⟨hne, fun c hc => by simpa using List.all_eq_true.mp hall c hc⟩ T f acc
      exact this
    · have hopen : context.sub s0 '\'' = some (.sq, []) := by rcases hs0 with rfl | rfl <;> rfl
      have htab : context.tableCheckAt .sq shlexInner = true := by decide
      have henc := Context.encOk_of_tableCheckAt htab rfl v hv
      have hclose : context.sub .sq '\'' = some (.plain, []) := rfl
      simp only [Core.Lexer.run, context.sub_ok hopen f acc, List.nil_append]
      rw [Core.Lexer.run_append, henc T f acc]
      simp only [Core.Lexer.run, hafter]
      rw [show context.after .sq = .sq from rfl, context.sub_ok hclose f (v.reverse ++ acc)]
      rfl

/-- `shlex.quote` between words: `cmd ` + quote(v). -/
theorem shlexQuote_none : ∀ v, context.ValidValue v → context.EncOk .none shlexQuote v :=
  shlexQuote_safe .none (.inl rfl)

/-- `shlex.quote` inside an unquoted word: `--file=` + quote(v). -/
theorem shlexQuote_plain : ∀ v, context.ValidValue v → context.EncOk .plain shlexQuote v :=
  shlexQuote_safe .plain (.inr rfl)

end LangSec.Shell
