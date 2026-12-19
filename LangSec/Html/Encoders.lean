import LangSec.Html.Lang

/-!
# HTML encoders

Real-world escapers as tables. Each is checked by evaluation (`tableCheckAt`) for
the place a hole is in: text, a double-quoted or a single-quoted attribute value.

* `pyHtmlEscape`: Python's `html.escape(s)` (`quote=True`, the default);
* `pyHtmlEscapeNoQuote`: `html.escape(s, quote=False)`: safe in text, not in
  attribute values;
* `htmlEscape`: the common five-character escaper (`&<>"'`, with `&#39;`), as in
  Spring's `HtmlUtils.htmlEscape(s, "UTF-8")` and many hand-written helpers;
* `springHtmlEscape`: Spring's `HtmlUtils.htmlEscape(s)` (no encoding given: it
  assumes ISO-8859-1 and also writes the 248 other characters HTML 4.01 has named
  references for, such as `&auml;`). Checked against Spring 7 for every code point.
  It writes U+2329 and U+232A as `&lang;` and `&rang;`, which HTML reads as U+27E8
  and U+27E9 today: a replacement (`subst`), not an escape;
* `owaspForHtml`, `owaspForHtmlContent`, `owaspForHtmlAttribute`: OWASP Java
  Encoder's `Encode.forHtml` (`&<>"'`, with `&#34;` and `&#39;`), `forHtmlContent`
  (`&<>` only: for text, not attribute values) and `forHtmlAttribute` (`&<"'`, not
  `>`: for quoted attribute values). All three write a space for the characters
  `owaspInvalid` lists. Checked against encoder 1.6.0 for every code point.
-/

namespace LangSec.Html

open LangSec.Core LangSec.Encoder

def pyHtmlEscape : Table :=
  .ofStrings [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;"), ('"', "&quot;"), ('\'', "&#x27;")]

def pyHtmlEscapeNoQuote : Table := .ofStrings [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;")]

def htmlEscape : Table :=
  .ofStrings [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;"), ('"', "&quot;"), ('\'', "&#39;")]

/-- The code points `lo, lo+1, ..., hi`, for code points outside the surrogates. -/
def charRange (lo hi : Nat) : List Char := (List.range (hi + 1 - lo)).map fun i => Char.ofNat (lo + i)

/-- What the OWASP Java Encoder's HTML encoders replace by a space: C0 controls but
tab, line feed and carriage return; DEL and the C1 controls but U+0085; and the
non-characters (U+FDD0..U+FDEF and the last two code points of every plane). -/
def owaspInvalid : List Char :=
  charRange 0x00 0x08 ++ charRange 0x0B 0x0C ++ charRange 0x0E 0x1F ++
  charRange 0x7F 0x84 ++ charRange 0x86 0x9F ++ charRange 0xFDD0 0xFDEF ++
  (List.range 17).flatMap fun p => charRange (p * 0x10000 + 0xFFFE) (p * 0x10000 + 0xFFFF)

/-- A table for the escapes `es`, plus a space for every character in `owaspInvalid`.
The space is a replacement, not an escape: those characters are read back as spaces
(`subst`). -/
def owaspTable (es : List (Char × String)) : Table :=
  { Table.ofStrings (es ++ owaspInvalid.map fun c => (c, " ")) with
    subst := owaspInvalid.map fun c => (c, ' ') }

def springHtmlEscape : Table :=
  { Table.ofStrings
    [('"', "&quot;"), ('&', "&amp;"), ('\'', "&#39;"), ('<', "&lt;"),
     ('>', "&gt;"), ('\u00a0', "&nbsp;"), ('\u00a1', "&iexcl;"), ('\u00a2', "&cent;"),
     ('\u00a3', "&pound;"), ('\u00a4', "&curren;"), ('\u00a5', "&yen;"), ('\u00a6', "&brvbar;"),
     ('\u00a7', "&sect;"), ('\u00a8', "&uml;"), ('\u00a9', "&copy;"), ('\u00aa', "&ordf;"),
     ('\u00ab', "&laquo;"), ('\u00ac', "&not;"), ('\u00ad', "&shy;"), ('\u00ae', "&reg;"),
     ('\u00af', "&macr;"), ('\u00b0', "&deg;"), ('\u00b1', "&plusmn;"), ('\u00b2', "&sup2;"),
     ('\u00b3', "&sup3;"), ('\u00b4', "&acute;"), ('\u00b5', "&micro;"), ('\u00b6', "&para;"),
     ('\u00b7', "&middot;"), ('\u00b8', "&cedil;"), ('\u00b9', "&sup1;"), ('\u00ba', "&ordm;"),
     ('\u00bb', "&raquo;"), ('\u00bc', "&frac14;"), ('\u00bd', "&frac12;"), ('\u00be', "&frac34;"),
     ('\u00bf', "&iquest;"), ('\u00c0', "&Agrave;"), ('\u00c1', "&Aacute;"), ('\u00c2', "&Acirc;"),
     ('\u00c3', "&Atilde;"), ('\u00c4', "&Auml;"), ('\u00c5', "&Aring;"), ('\u00c6', "&AElig;"),
     ('\u00c7', "&Ccedil;"), ('\u00c8', "&Egrave;"), ('\u00c9', "&Eacute;"), ('\u00ca', "&Ecirc;"),
     ('\u00cb', "&Euml;"), ('\u00cc', "&Igrave;"), ('\u00cd', "&Iacute;"), ('\u00ce', "&Icirc;"),
     ('\u00cf', "&Iuml;"), ('\u00d0', "&ETH;"), ('\u00d1', "&Ntilde;"), ('\u00d2', "&Ograve;"),
     ('\u00d3', "&Oacute;"), ('\u00d4', "&Ocirc;"), ('\u00d5', "&Otilde;"), ('\u00d6', "&Ouml;"),
     ('\u00d7', "&times;"), ('\u00d8', "&Oslash;"), ('\u00d9', "&Ugrave;"), ('\u00da', "&Uacute;"),
     ('\u00db', "&Ucirc;"), ('\u00dc', "&Uuml;"), ('\u00dd', "&Yacute;"), ('\u00de', "&THORN;"),
     ('\u00df', "&szlig;"), ('\u00e0', "&agrave;"), ('\u00e1', "&aacute;"), ('\u00e2', "&acirc;"),
     ('\u00e3', "&atilde;"), ('\u00e4', "&auml;"), ('\u00e5', "&aring;"), ('\u00e6', "&aelig;"),
     ('\u00e7', "&ccedil;"), ('\u00e8', "&egrave;"), ('\u00e9', "&eacute;"), ('\u00ea', "&ecirc;"),
     ('\u00eb', "&euml;"), ('\u00ec', "&igrave;"), ('\u00ed', "&iacute;"), ('\u00ee', "&icirc;"),
     ('\u00ef', "&iuml;"), ('\u00f0', "&eth;"), ('\u00f1', "&ntilde;"), ('\u00f2', "&ograve;"),
     ('\u00f3', "&oacute;"), ('\u00f4', "&ocirc;"), ('\u00f5', "&otilde;"), ('\u00f6', "&ouml;"),
     ('\u00f7', "&divide;"), ('\u00f8', "&oslash;"), ('\u00f9', "&ugrave;"), ('\u00fa', "&uacute;"),
     ('\u00fb', "&ucirc;"), ('\u00fc', "&uuml;"), ('\u00fd', "&yacute;"), ('\u00fe', "&thorn;"),
     ('\u00ff', "&yuml;"), ('\u0152', "&OElig;"), ('\u0153', "&oelig;"), ('\u0160', "&Scaron;"),
     ('\u0161', "&scaron;"), ('\u0178', "&Yuml;"), ('\u0192', "&fnof;"), ('\u02c6', "&circ;"),
     ('\u02dc', "&tilde;"), ('\u0391', "&Alpha;"), ('\u0392', "&Beta;"), ('\u0393', "&Gamma;"),
     ('\u0394', "&Delta;"), ('\u0395', "&Epsilon;"), ('\u0396', "&Zeta;"), ('\u0397', "&Eta;"),
     ('\u0398', "&Theta;"), ('\u0399', "&Iota;"), ('\u039a', "&Kappa;"), ('\u039b', "&Lambda;"),
     ('\u039c', "&Mu;"), ('\u039d', "&Nu;"), ('\u039e', "&Xi;"), ('\u039f', "&Omicron;"),
     ('\u03a0', "&Pi;"), ('\u03a1', "&Rho;"), ('\u03a3', "&Sigma;"), ('\u03a4', "&Tau;"),
     ('\u03a5', "&Upsilon;"), ('\u03a6', "&Phi;"), ('\u03a7', "&Chi;"), ('\u03a8', "&Psi;"),
     ('\u03a9', "&Omega;"), ('\u03b1', "&alpha;"), ('\u03b2', "&beta;"), ('\u03b3', "&gamma;"),
     ('\u03b4', "&delta;"), ('\u03b5', "&epsilon;"), ('\u03b6', "&zeta;"), ('\u03b7', "&eta;"),
     ('\u03b8', "&theta;"), ('\u03b9', "&iota;"), ('\u03ba', "&kappa;"), ('\u03bb', "&lambda;"),
     ('\u03bc', "&mu;"), ('\u03bd', "&nu;"), ('\u03be', "&xi;"), ('\u03bf', "&omicron;"),
     ('\u03c0', "&pi;"), ('\u03c1', "&rho;"), ('\u03c2', "&sigmaf;"), ('\u03c3', "&sigma;"),
     ('\u03c4', "&tau;"), ('\u03c5', "&upsilon;"), ('\u03c6', "&phi;"), ('\u03c7', "&chi;"),
     ('\u03c8', "&psi;"), ('\u03c9', "&omega;"), ('\u03d1', "&thetasym;"), ('\u03d2', "&upsih;"),
     ('\u03d6', "&piv;"), ('\u2002', "&ensp;"), ('\u2003', "&emsp;"), ('\u2009', "&thinsp;"),
     ('\u200c', "&zwnj;"), ('\u200d', "&zwj;"), ('\u200e', "&lrm;"), ('\u200f', "&rlm;"),
     ('\u2013', "&ndash;"), ('\u2014', "&mdash;"), ('\u2018', "&lsquo;"), ('\u2019', "&rsquo;"),
     ('\u201a', "&sbquo;"), ('\u201c', "&ldquo;"), ('\u201d', "&rdquo;"), ('\u201e', "&bdquo;"),
     ('\u2020', "&dagger;"), ('\u2021', "&Dagger;"), ('\u2022', "&bull;"), ('\u2026', "&hellip;"),
     ('\u2030', "&permil;"), ('\u2032', "&prime;"), ('\u2033', "&Prime;"), ('\u2039', "&lsaquo;"),
     ('\u203a', "&rsaquo;"), ('\u203e', "&oline;"), ('\u2044', "&frasl;"), ('\u20ac', "&euro;"),
     ('\u2111', "&image;"), ('\u2118', "&weierp;"), ('\u211c', "&real;"), ('\u2122', "&trade;"),
     ('\u2135', "&alefsym;"), ('\u2190', "&larr;"), ('\u2191', "&uarr;"), ('\u2192', "&rarr;"),
     ('\u2193', "&darr;"), ('\u2194', "&harr;"), ('\u21b5', "&crarr;"), ('\u21d0', "&lArr;"),
     ('\u21d1', "&uArr;"), ('\u21d2', "&rArr;"), ('\u21d3', "&dArr;"), ('\u21d4', "&hArr;"),
     ('\u2200', "&forall;"), ('\u2202', "&part;"), ('\u2203', "&exist;"), ('\u2205', "&empty;"),
     ('\u2207', "&nabla;"), ('\u2208', "&isin;"), ('\u2209', "&notin;"), ('\u220b', "&ni;"),
     ('\u220f', "&prod;"), ('\u2211', "&sum;"), ('\u2212', "&minus;"), ('\u2217', "&lowast;"),
     ('\u221a', "&radic;"), ('\u221d', "&prop;"), ('\u221e', "&infin;"), ('\u2220', "&ang;"),
     ('\u2227', "&and;"), ('\u2228', "&or;"), ('\u2229', "&cap;"), ('\u222a', "&cup;"),
     ('\u222b', "&int;"), ('\u2234', "&there4;"), ('\u223c', "&sim;"), ('\u2245', "&cong;"),
     ('\u2248', "&asymp;"), ('\u2260', "&ne;"), ('\u2261', "&equiv;"), ('\u2264', "&le;"),
     ('\u2265', "&ge;"), ('\u2282', "&sub;"), ('\u2283', "&sup;"), ('\u2284', "&nsub;"),
     ('\u2286', "&sube;"), ('\u2287', "&supe;"), ('\u2295', "&oplus;"), ('\u2297', "&otimes;"),
     ('\u22a5', "&perp;"), ('\u22c5', "&sdot;"), ('\u2308', "&lceil;"), ('\u2309', "&rceil;"),
     ('\u230a', "&lfloor;"), ('\u230b', "&rfloor;"), ('\u2329', "&lang;"), ('\u232a', "&rang;"),
     ('\u25ca', "&loz;"), ('\u2660', "&spades;"), ('\u2663', "&clubs;"), ('\u2665', "&hearts;"),
     ('\u2666', "&diams;")] with
    subst := [('\u2329', '\u27e8'), ('\u232a', '\u27e9')] }

def owaspForHtml : Table :=
  owaspTable [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;"), ('"', "&#34;"), ('\'', "&#39;")]

def owaspForHtmlContent : Table := owaspTable [('&', "&amp;"), ('<', "&lt;"), ('>', "&gt;")]

def owaspForHtmlAttribute : Table :=
  owaspTable [('&', "&amp;"), ('<', "&lt;"), ('"', "&#34;"), ('\'', "&#39;")]

theorem pyHtmlEscape_safe :
    context.tableCheckAt (.text, .body) pyHtmlEscape = true ∧
    context.tableCheckAt (.dq, .body) pyHtmlEscape = true ∧
    context.tableCheckAt (.sq, .body) pyHtmlEscape = true := by decide

theorem pyHtmlEscapeNoQuote_text : context.tableCheckAt (.text, .body) pyHtmlEscapeNoQuote = true := by
  decide

theorem pyHtmlEscapeNoQuote_dq : context.tableCheckAt (.dq, .body) pyHtmlEscapeNoQuote = false := by
  decide

theorem htmlEscape_safe :
    context.tableCheckAt (.text, .body) htmlEscape = true ∧
    context.tableCheckAt (.dq, .body) htmlEscape = true ∧
    context.tableCheckAt (.sq, .body) htmlEscape = true := by decide

theorem springHtmlEscape_safe :
    context.tableCheckAt (.text, .body) springHtmlEscape = true ∧
    context.tableCheckAt (.dq, .body) springHtmlEscape = true ∧
    context.tableCheckAt (.sq, .body) springHtmlEscape = true := by decide +kernel

theorem owaspForHtml_safe :
    context.tableCheckAt (.text, .body) owaspForHtml = true ∧
    context.tableCheckAt (.dq, .body) owaspForHtml = true ∧
    context.tableCheckAt (.sq, .body) owaspForHtml = true := by decide +kernel

theorem owaspForHtmlContent_text :
    context.tableCheckAt (.text, .body) owaspForHtmlContent = true := by decide +kernel

theorem owaspForHtmlContent_dq :
    context.tableCheckAt (.dq, .body) owaspForHtmlContent = false := by decide +kernel

theorem owaspForHtmlAttribute_safe :
    context.tableCheckAt (.text, .body) owaspForHtmlAttribute = true ∧
    context.tableCheckAt (.dq, .body) owaspForHtmlAttribute = true ∧
    context.tableCheckAt (.sq, .body) owaspForHtmlAttribute = true := by decide +kernel

end LangSec.Html
