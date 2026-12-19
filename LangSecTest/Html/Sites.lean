import LangSec.Examples.HtmlSpecs

/-!
# Tests for HTML sites and verdicts
-/

namespace LangSecTest.Html

open LangSec LangSec.Core LangSec.Html LangSec.Examples

def status (s : Html.SiteSpec) : String :=
  match s.verdict with
  | .proved _ => "proved"
  | .counterexample _ => "counterexample"
  | .notProved _ => "not-proved"

def cxValue (s : Html.SiteSpec) : Option String :=
  match s.verdict with
  | .counterexample cx => some (String.ofList cx.value)
  | _ => none

def site (pre : String) (g : Core.Guard lang) (post : String) : Html.SiteSpec :=
  { name := "", pre, holes := [(g, post)] }

#guard status greeting == "proved"
#guard status profileLink == "proved"
#guard status imgAltNoQuote == "counterexample"
#guard cxValue imgAltNoQuote == some "\" onmouseover=\"alert(1)"
#guard status commentRaw == "counterexample"
#guard cxValue commentRaw == some "<script>alert(1)</script>"
#guard status linkFullUrl == "not-proved"
#guard status onclickHandler == "not-proved"
#guard status scriptString == "not-proved"

-- Single-quoted attributes need the single quote escaped.
#guard status (site "<a title='" (.table pyHtmlEscape) "'>") == "proved"
#guard status (site "<a title='" (.table pyHtmlEscapeNoQuote) "'>") == "counterexample"
-- In text, quote=False is enough.
#guard status (site "<p>" (.table pyHtmlEscapeNoQuote) "</p>") == "proved"
-- A URL attribute with a fixed scheme or path before the hole.
#guard status (site "<a href=\"https://example.com/search?q=" (.table htmlEscape) "\">") == "proved"
#guard status (site "<img src=\"" (.table htmlEscape) "\">") == "not-proved"
#guard status (site "<img src=\"java" (.table htmlEscape) "\">") == "not-proved"
-- Other places that are not text: unquoted value, inside a tag, comments, srcdoc, style.
#guard status (site "<a title=" (.table htmlEscape) ">") == "not-proved"
#guard status (site "<a " (.table htmlEscape) ">") == "not-proved"
#guard status (site "<!-- " (.table htmlEscape) " -->") == "not-proved"
#guard status (site "<iframe srcdoc=\"" (.table htmlEscape) "\"></iframe>") == "not-proved"
#guard status (site "<p style=\"color: " (.table htmlEscape) "\">") == "not-proved"
#guard status (site "<textarea>" (.table htmlEscape) "</textarea>") == "not-proved"
-- A charset validator in text.
#guard status (site "<span>" (.charset "0123456789".toList) "</span>") == "proved"
-- A hole in text right before a tag, and at the very end.
#guard status (site "<b>" (.table htmlEscape) "") == "proved"
-- Constant text around the value, with references.
#guard status (site "<p>Tom &amp; " (.table htmlEscape) " &lt;3</p>") == "proved"


-- Lossy tables: the OWASP Java Encoder writes a space for control characters.
#guard status (site "<p>" (.table owaspForHtml) "</p>") == "proved"
#guard status (site "<a title=\"" (.table owaspForHtml) "\">") == "proved"
#guard status (site "<a title='" (.table owaspForHtmlAttribute) "'>") == "proved"
#guard status (site "<p>" (.table owaspForHtmlContent) "</p>") == "proved"
#guard status (site "<a title=\"" (.table owaspForHtmlContent) "\">") == "counterexample"
#guard cxValue (site "<a title=\"" (.table owaspForHtmlContent) "\">") == some "\" onmouseover=\"alert(1)"
-- Without `subst`, the replacement is not read back as the value: the check reports the
-- first such character (no injection, but the value changes).
#guard status (site "<p>" (.table { owaspForHtml with subst := [] }) "</p>") == "counterexample"
#guard cxValue (site "<p>" (.table { owaspForHtml with subst := [] }) "</p>") == some "\x01"
-- A `subst` entry must say what the output is read back as: `"` written as a space is not
-- read back as `'`.
#guard status (site "<a title=\"" (.table { entries := [('"', [' ']), ('&', "&amp;".toList), ('<', "&lt;".toList)], subst := [('"', '\'')] }) "\">") == "counterexample"
#guard status (site "<a title=\"" (.table { entries := [('"', [' ']), ('&', "&amp;".toList), ('<', "&lt;".toList)], subst := [('"', ' ')] }) "\">") == "proved"
-- `verdict_sound` reads the value back with the replacements: a control character as a space.
#guard (match (site "<p>" (.table owaspForHtml) "</p>").verdict with
  | .proved skel => decide (Core.fill skel (Core.Spec.normalizeAll [((.table owaspForHtml : Core.Guard lang), "</p>")] ["a\x01b".toList]) = Core.fill skel ["a b".toList])
  | _ => false)
