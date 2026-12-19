import LangSec.Examples.ShellSpecs

/-!
# Tests for shell sites and verdicts
-/

namespace LangSecTest.Shell

open LangSec LangSec.Core LangSec.Shell LangSec.Examples

def status (s : Shell.SiteSpec) : String :=
  match s.verdict with
  | .proved _ => "proved"
  | .counterexample _ => "counterexample"
  | .notProved _ => "not-proved"

def cxValue (s : Shell.SiteSpec) : Option String :=
  match s.verdict with
  | .counterexample cx => some (String.ofList cx.value)
  | _ => none

#guard status convertShlex == "proved"
#guard status grepSingleQuoted == "proved"
#guard status echoDoubleQuoted == "proved"
#guard status pingRaw == "counterexample"
#guard cxValue pingRaw == some "x; id #"
#guard status rmTableUnquoted == "counterexample"
#guard cxValue rmTableUnquoted == some "x; id #"
#guard status dqWithoutDollar == "counterexample"
#guard status commandFromValue == "not-proved"

-- A hole as the target of a redirection, after a space.
#guard status { name := "", pre := "sort data > ", holes := [(.encoder .none shlexQuote shlexQuote_none, "")] : Shell.SiteSpec } == "proved"
-- Directly after the operator: not checkable.
#guard status { name := "", pre := "sort data >", holes := [(.encoder .none shlexQuote shlexQuote_none, "")] : Shell.SiteSpec } == "not-proved"
-- After an assignment the next word is the command name.
#guard status { name := "", pre := "A=1 ", holes := [(.encoder .none shlexQuote shlexQuote_none, "")] : Shell.SiteSpec } == "not-proved"
-- After an operator, too.
#guard status { name := "", pre := "cd /tmp && ", holes := [(.encoder .none shlexQuote shlexQuote_none, "")] : Shell.SiteSpec } == "not-proved"
-- Directly followed by a redirection: the value could be an IO number.
#guard status { name := "", pre := "cmd ", holes := [(.encoder .none shlexQuote shlexQuote_none, ">out")] : Shell.SiteSpec } == "not-proved"
-- Inside an unquoted word, with constant text around it.
#guard status { name := "", pre := "tar -cf backup-", holes := [(.encoder .plain shlexQuote shlexQuote_plain, ".tar /srv")] : Shell.SiteSpec } == "proved"
-- A digits validator between words.
#guard status { name := "", pre := "kill -9 ", holes := [(.charset "0123456789".toList, "")] : Shell.SiteSpec } == "proved"
-- `#` is not plain at the start of a word: a charset that allows it is rejected.
#guard status { name := "", pre := "echo ", holes := [(.charset "#a".toList, "")] : Shell.SiteSpec } != "proved"
-- Two holes in one word.
#guard status { name := "", pre := "echo '", holes := [(.table sqEscape, "-"), (.table sqEscape, "'")] : Shell.SiteSpec } == "not-proved"
-- Two holes in two words.
#guard status { name := "", pre := "cp -- ", holes := [(.encoder .none shlexQuote shlexQuote_none, " "), (.encoder .none shlexQuote shlexQuote_none, "")] : Shell.SiteSpec } == "proved"

/-- Backslash before every character that is special outside quotes; a newline is quoted,
since backslash-newline is a line continuation. -/
def backslashAll : LangSec.Encoder.Table :=
  { entries := (('#' :: unquotedSpecials).filter (· != '\n')).map (fun c => (c, ['\\', c])) ++
      [('\n', "'\n'".toList)] }

-- Safe inside a word, where the word exists anyway.
#guard status { name := "", pre := "useradd --comment=", holes := [(.table backslashAll, " bob")] : Shell.SiteSpec } == "proved"
-- Between words the empty value removes the argument: the counterexample is "".
#guard status { name := "", pre := "rm -f -- ", holes := [(.table backslashAll, "")] : Shell.SiteSpec } == "counterexample"
#guard cxValue { name := "", pre := "rm -f -- ", holes := [(.table backslashAll, "")] : Shell.SiteSpec } == some ""
