import LangSec.Examples.Encoders

/-!
# Tests for table encoders

The safe cases are theorems in `LangSec.Examples.lean`. Here: the unsafe
cases. For each, `violation` names the character the check fails on, and lexing
the attack shows what goes wrong.
-/

namespace LangSecTest.Encoder

open LangSec.Sql LangSec.Encoder LangSec.Examples

/-- Lex `q ++ encode v ++ q`. -/
def lexQuoted (d : Dialect) (q : Char) (t : Table) (v : String) :
    Except LexError (List Token) :=
  lexList d ([q] ++ t.encode v.toList ++ [q])

def isOkWith (r : Except LexError (List Token)) (toks : List Token) : Bool :=
  match r with
  | .ok t => t == toks
  | .error _ => false

def isError (r : Except LexError (List Token)) : Bool :=
  match r with
  | .ok _ => false
  | .error _ => true

/-! ## Safe cases: the check passes, the round trip holds on samples -/

#guard Table.check .postgres '\'' quoteDoubling
#guard Table.violation .postgres '\'' quoteDoubling == none
#guard isOkWith (lexQuoted .postgres '\'' quoteDoubling "\\' OR 1=1 -- ")
  [.str "\\' OR 1=1 -- ".toList]

#guard Table.check .mysql '\'' mysqlRealEscapeString
#guard isOkWith (lexQuoted .mysql '\'' mysqlRealEscapeString "\\' OR 1=1 -- ")
  [.str "\\' OR 1=1 -- ".toList]

/-! ## Quote doubling in MySQL: the backslash is not escaped -/

#guard Table.violation .mysql '\'' quoteDoubling == some '\\'
-- The single character already breaks the literal: `'\'` is unterminated.
#guard isError (lexQuoted .mysql '\'' quoteDoubling "\\")
-- The full attack: the value leaves the literal and injects `OR 1=1`.
#guard isOkWith (lexQuoted .mysql '\'' quoteDoubling "\\' OR 1=1 -- ")
  [.str ['\''], .word "OR".toList, .num ['1'], .op '=', .num ['1'], .comment]

/-! ## Backslash escaping, used in the wrong place -/

-- In PostgreSQL a backslash is not an escape, so `\'` ends the literal.
#guard Table.violation .postgres '\'' backslashEscape == some '\''
#guard isOkWith (lexQuoted .postgres '\'' backslashEscape "' OR 1=1 -- ")
  [.str ['\\'], .word "OR".toList, .num ['1'], .op '=', .num ['1'], .comment]

-- In MySQL `"..."` literals, `"` is not escaped by this table.
#guard Table.violation .mysql '"' backslashEscape == some '"'
#guard isOkWith (lexQuoted .mysql '"' backslashEscape "\" OR 1=1 -- ")
  [.str [], .word "OR".toList, .num ['1'], .op '=', .num ['1'], .comment]

/-! ## The empty table -/

#guard Table.violation .postgres '\'' { entries := [] } == some '\''
#guard Table.violation .mysql '\'' { entries := [] } == some '\''

end LangSecTest.Encoder
