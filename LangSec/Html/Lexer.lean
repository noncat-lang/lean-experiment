import LangSec.Core.Spec

/-!
# HTML tokenizer model

A token-level model of HTML, following the tokenizer of the WHATWG HTML
standard (section 13.2.5, "Tokenization") where it covers a construct, and
failing closed everywhere else. The security property is about tokens: the
document has exactly the intended tags, attributes, comments and text, and each
hole's value is part of exactly one text token or one quoted attribute value.

## Tokens

* `text s`: character data, with character references decoded. A text token is
  emitted before every `<` and at the end of the input, even when it is empty;
* `startTag name`, then one `attr name value` per attribute, then `tagEnd
  selfClosing`;
* `endTag name`, `comment`, `doctype`.

Tag and attribute names are lowercased, as the tokenizer does.

## What the model covers

* text, with the named character references of HTML 4.01 and `&apos;`
  (`namedRefs`), `&#NNN;` and `&#xHHH;` (always with the semicolon);
* start tags with attributes: double-quoted, single-quoted and unquoted values,
  and attributes without a value; end tags without attributes;
* comments `<!-- ... -->`, and `<!DOCTYPE ...>`;
* the raw text elements `script`, `style`, `xmp`, `iframe`, `noembed`,
  `noframes`, and the escapable raw text elements `textarea`, `title`: their
  content is skipped up to the end tag, and is never a place for a value. In a
  `script`, `<!` is an error: `<!--` starts the script data escape states, in
  which `</script>` may not end the element.

## Fail closed

Errors, never guesses: `<` not followed by a letter, `/` or `!`; `&` not starting
one of the references above; NUL; carriage return (the input stream turns it
into a newline); attributes in end tags; unusual characters in names and
unquoted values; `<!-->`, `<!--->` and `--!>`; CDATA sections; the elements
`plaintext`, `noscript`, `svg` and `math` (foreign content), and a self-closing
raw text element.

## What is not covered

Tokens, not the tree: how the tree builder nests the tags (for example inside a
`table`) is a separate question. And semantics: whether an attribute's value is
code (`on*`, `style`), a URL that could be `javascript:`, or a document
(`srcdoc`) is decided by the places where a value may go
(`LangSec/Html/Lang.lean`), not by this lexer.
-/

namespace LangSec.Html

inductive Tok where
  | text (s : List Char)
  | startTag (name : List Char)
  | attr (name value : List Char)
  | tagEnd (selfClosing : Bool)
  | endTag (name : List Char)
  | comment
  | doctype
  deriving Repr, DecidableEq

inductive Err where
  | unsupported (what : String)
  | unexpectedChar (c : Char)
  | unterminated (what : String)
  deriving Repr

/-- Where a value can be: text, or a double- or single-quoted attribute value. -/
inductive Kind where
  | text
  | dq
  | sq
  deriving Repr, DecidableEq

/-- Inside text or an attribute value: the body, or a character reference. -/
inductive RSub where
  | body
  /-- After `&`: the name so far (reversed). -/
  | ref (name : List Char)
  /-- After `&#`. -/
  | numStart
  /-- After `&#` and digits (reversed). -/
  | num (ds : List Char)
  /-- After `&#x`. -/
  | hexStart
  /-- After `&#x` and hex digits (reversed). -/
  | hex (ds : List Char)
  deriving Repr, DecidableEq

/-- Comment states, after `<!--`. -/
inductive CSub where
  | start
  | startDash
  | body
  | dash
  | dashDash
  deriving Repr, DecidableEq

inductive Mode where
  /-- Text. -/
  | data (r : RSub) (acc : List Char)
  | tagOpen
  | endTagOpen
  | tagName (name : List Char)
  | endTagName (name : List Char)
  | beforeAttrName (tag : List Char)
  | attrName (tag name : List Char)
  | afterAttrName (tag name : List Char)
  | beforeAttrValue (tag name : List Char)
  /-- A quoted attribute value (`k` is `dq` or `sq`). -/
  | attrValue (k : Kind) (tag name : List Char) (r : RSub) (acc : List Char)
  | attrUnquoted (tag name acc : List Char)
  | afterAttrQuoted (tag : List Char)
  | selfClosing (tag : List Char)
  | markup
  | commentOpen
  | comment (s : CSub)
  | doctype
  /-- Inside a raw text element `tag`, with `k` characters of `</tag` matched. -/
  | rawText (tag : List Char) (k : Nat)
  /-- After `</tag` inside a raw text element. -/
  | rawEnd (tag : List Char)
  deriving Repr, DecidableEq

/-! ## Character classes -/

def isAsciiAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def isAsciiAlnum (c : Char) : Bool := isAsciiAlpha c || isAsciiDigit c
def isHexDigit (c : Char) : Bool :=
  isAsciiDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- Whitespace between attributes: tab, line feed, form feed, space. -/
def isSpace (c : Char) : Bool := c == '\t' || c == '\n' || c == '\x0c' || c == ' '

def lower (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def isTagNameChar (c : Char) : Bool := isAsciiAlnum c || c == '-'
def isAttrNameChar (c : Char) : Bool := isAsciiAlnum c || c == '-' || c == '_' || c == ':' || c == '.'

/-- Characters allowed in an unquoted attribute value. -/
def isUnquotedChar (c : Char) : Bool :=
  !isSpace c && !"\"'<=`>&\x00\r".toList.contains c

def isDoctypeChar (c : Char) : Bool :=
  isAsciiAlnum c || " \"'-/.:".toList.contains c

/-- Elements whose content is not tokenized as HTML until their end tag. -/
def rawTextTags : List String :=
  ["script", "style", "xmp", "iframe", "noembed", "noframes", "textarea", "title"]

/-- Elements the model does not cover. -/
def unsupportedTags : List String := ["plaintext", "noscript", "svg", "math"]

/-! ## Character references -/

/-- The named references the model covers: `&apos;` and the 252 of HTML 4.01 (which
Spring's `HtmlUtils.htmlEscape` writes), with their meaning in HTML today. That is
their HTML 4.01 meaning for all but `&lang;` and `&rang;`, which stand for U+27E8 and
U+27E9 now, not U+2329 and U+232A. Each is checked against html5lib by
`scripts/test-html.sh`. -/
def namedRefs : List (String × Char) :=
  [("apos", '\''),
   ("quot", '"'), ("amp", '&'), ("lt", '<'), ("gt", '>'),
   ("nbsp", '\u00a0'), ("iexcl", '\u00a1'), ("cent", '\u00a2'), ("pound", '\u00a3'),
   ("curren", '\u00a4'), ("yen", '\u00a5'), ("brvbar", '\u00a6'), ("sect", '\u00a7'),
   ("uml", '\u00a8'), ("copy", '\u00a9'), ("ordf", '\u00aa'), ("laquo", '\u00ab'),
   ("not", '\u00ac'), ("shy", '\u00ad'), ("reg", '\u00ae'), ("macr", '\u00af'),
   ("deg", '\u00b0'), ("plusmn", '\u00b1'), ("sup2", '\u00b2'), ("sup3", '\u00b3'),
   ("acute", '\u00b4'), ("micro", '\u00b5'), ("para", '\u00b6'), ("middot", '\u00b7'),
   ("cedil", '\u00b8'), ("sup1", '\u00b9'), ("ordm", '\u00ba'), ("raquo", '\u00bb'),
   ("frac14", '\u00bc'), ("frac12", '\u00bd'), ("frac34", '\u00be'), ("iquest", '\u00bf'),
   ("Agrave", '\u00c0'), ("Aacute", '\u00c1'), ("Acirc", '\u00c2'), ("Atilde", '\u00c3'),
   ("Auml", '\u00c4'), ("Aring", '\u00c5'), ("AElig", '\u00c6'), ("Ccedil", '\u00c7'),
   ("Egrave", '\u00c8'), ("Eacute", '\u00c9'), ("Ecirc", '\u00ca'), ("Euml", '\u00cb'),
   ("Igrave", '\u00cc'), ("Iacute", '\u00cd'), ("Icirc", '\u00ce'), ("Iuml", '\u00cf'),
   ("ETH", '\u00d0'), ("Ntilde", '\u00d1'), ("Ograve", '\u00d2'), ("Oacute", '\u00d3'),
   ("Ocirc", '\u00d4'), ("Otilde", '\u00d5'), ("Ouml", '\u00d6'), ("times", '\u00d7'),
   ("Oslash", '\u00d8'), ("Ugrave", '\u00d9'), ("Uacute", '\u00da'), ("Ucirc", '\u00db'),
   ("Uuml", '\u00dc'), ("Yacute", '\u00dd'), ("THORN", '\u00de'), ("szlig", '\u00df'),
   ("agrave", '\u00e0'), ("aacute", '\u00e1'), ("acirc", '\u00e2'), ("atilde", '\u00e3'),
   ("auml", '\u00e4'), ("aring", '\u00e5'), ("aelig", '\u00e6'), ("ccedil", '\u00e7'),
   ("egrave", '\u00e8'), ("eacute", '\u00e9'), ("ecirc", '\u00ea'), ("euml", '\u00eb'),
   ("igrave", '\u00ec'), ("iacute", '\u00ed'), ("icirc", '\u00ee'), ("iuml", '\u00ef'),
   ("eth", '\u00f0'), ("ntilde", '\u00f1'), ("ograve", '\u00f2'), ("oacute", '\u00f3'),
   ("ocirc", '\u00f4'), ("otilde", '\u00f5'), ("ouml", '\u00f6'), ("divide", '\u00f7'),
   ("oslash", '\u00f8'), ("ugrave", '\u00f9'), ("uacute", '\u00fa'), ("ucirc", '\u00fb'),
   ("uuml", '\u00fc'), ("yacute", '\u00fd'), ("thorn", '\u00fe'), ("yuml", '\u00ff'),
   ("OElig", '\u0152'), ("oelig", '\u0153'), ("Scaron", '\u0160'), ("scaron", '\u0161'),
   ("Yuml", '\u0178'), ("fnof", '\u0192'), ("circ", '\u02c6'), ("tilde", '\u02dc'),
   ("Alpha", '\u0391'), ("Beta", '\u0392'), ("Gamma", '\u0393'), ("Delta", '\u0394'),
   ("Epsilon", '\u0395'), ("Zeta", '\u0396'), ("Eta", '\u0397'), ("Theta", '\u0398'),
   ("Iota", '\u0399'), ("Kappa", '\u039a'), ("Lambda", '\u039b'), ("Mu", '\u039c'),
   ("Nu", '\u039d'), ("Xi", '\u039e'), ("Omicron", '\u039f'), ("Pi", '\u03a0'),
   ("Rho", '\u03a1'), ("Sigma", '\u03a3'), ("Tau", '\u03a4'), ("Upsilon", '\u03a5'),
   ("Phi", '\u03a6'), ("Chi", '\u03a7'), ("Psi", '\u03a8'), ("Omega", '\u03a9'),
   ("alpha", '\u03b1'), ("beta", '\u03b2'), ("gamma", '\u03b3'), ("delta", '\u03b4'),
   ("epsilon", '\u03b5'), ("zeta", '\u03b6'), ("eta", '\u03b7'), ("theta", '\u03b8'),
   ("iota", '\u03b9'), ("kappa", '\u03ba'), ("lambda", '\u03bb'), ("mu", '\u03bc'),
   ("nu", '\u03bd'), ("xi", '\u03be'), ("omicron", '\u03bf'), ("pi", '\u03c0'),
   ("rho", '\u03c1'), ("sigmaf", '\u03c2'), ("sigma", '\u03c3'), ("tau", '\u03c4'),
   ("upsilon", '\u03c5'), ("phi", '\u03c6'), ("chi", '\u03c7'), ("psi", '\u03c8'),
   ("omega", '\u03c9'), ("thetasym", '\u03d1'), ("upsih", '\u03d2'), ("piv", '\u03d6'),
   ("ensp", '\u2002'), ("emsp", '\u2003'), ("thinsp", '\u2009'), ("zwnj", '\u200c'),
   ("zwj", '\u200d'), ("lrm", '\u200e'), ("rlm", '\u200f'), ("ndash", '\u2013'),
   ("mdash", '\u2014'), ("lsquo", '\u2018'), ("rsquo", '\u2019'), ("sbquo", '\u201a'),
   ("ldquo", '\u201c'), ("rdquo", '\u201d'), ("bdquo", '\u201e'), ("dagger", '\u2020'),
   ("Dagger", '\u2021'), ("bull", '\u2022'), ("hellip", '\u2026'), ("permil", '\u2030'),
   ("prime", '\u2032'), ("Prime", '\u2033'), ("lsaquo", '\u2039'), ("rsaquo", '\u203a'),
   ("oline", '\u203e'), ("frasl", '\u2044'), ("euro", '\u20ac'), ("image", '\u2111'),
   ("weierp", '\u2118'), ("real", '\u211c'), ("trade", '\u2122'), ("alefsym", '\u2135'),
   ("larr", '\u2190'), ("uarr", '\u2191'), ("rarr", '\u2192'), ("darr", '\u2193'),
   ("harr", '\u2194'), ("crarr", '\u21b5'), ("lArr", '\u21d0'), ("uArr", '\u21d1'),
   ("rArr", '\u21d2'), ("dArr", '\u21d3'), ("hArr", '\u21d4'), ("forall", '\u2200'),
   ("part", '\u2202'), ("exist", '\u2203'), ("empty", '\u2205'), ("nabla", '\u2207'),
   ("isin", '\u2208'), ("notin", '\u2209'), ("ni", '\u220b'), ("prod", '\u220f'),
   ("sum", '\u2211'), ("minus", '\u2212'), ("lowast", '\u2217'), ("radic", '\u221a'),
   ("prop", '\u221d'), ("infin", '\u221e'), ("ang", '\u2220'), ("and", '\u2227'),
   ("or", '\u2228'), ("cap", '\u2229'), ("cup", '\u222a'), ("int", '\u222b'),
   ("there4", '\u2234'), ("sim", '\u223c'), ("cong", '\u2245'), ("asymp", '\u2248'),
   ("ne", '\u2260'), ("equiv", '\u2261'), ("le", '\u2264'), ("ge", '\u2265'),
   ("sub", '\u2282'), ("sup", '\u2283'), ("nsub", '\u2284'), ("sube", '\u2286'),
   ("supe", '\u2287'), ("oplus", '\u2295'), ("otimes", '\u2297'), ("perp", '\u22a5'),
   ("sdot", '\u22c5'), ("lceil", '\u2308'), ("rceil", '\u2309'), ("lfloor", '\u230a'),
   ("rfloor", '\u230b'), ("lang", '\u27e8'), ("rang", '\u27e9'), ("loz", '\u25ca'),
   ("spades", '\u2660'), ("clubs", '\u2663'), ("hearts", '\u2665'), ("diams", '\u2666')]

def namedRef (name : List Char) : Option Char :=
  (namedRefs.find? (·.1.toList == name)).map (·.2)

def digitVal (c : Char) : Nat :=
  if isAsciiDigit c then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else c.toNat - 'A'.toNat + 10

/-- The number written by `ds` (in order) in base `b`. -/
def numVal (b : Nat) (ds : List Char) : Nat := ds.foldl (fun n c => n * b + digitVal c) 0

/-- The character a numeric reference stands for, if the model covers it: not NUL, not a
surrogate, not beyond Unicode, not CR, and not 0x80 to 0x9F (which the tokenizer maps
through a windows-1252 table). -/
def numRef (n : Nat) : Option Char :=
  if n == 0 || n == 0x0D || (0x80 ≤ n && n ≤ 0x9F) || (0xD800 ≤ n && n ≤ 0xDFFF) ||
    n > 0x10FFFF then none
  else some (Char.ofNat n)

/-! ## Inside text and quoted attribute values -/

/-- The character that ends the content of kind `k`. -/
def closer : Kind → Char
  | .text => '<'
  | .dq => '"'
  | .sq => '\''

/-- The lexer inside text or a quoted attribute value of kind `k`, without the
accumulator: the next sub-mode and the characters the content gets (reversed), or `none`
if `c` ends the content or is not covered. -/
def subR (k : Kind) (r : RSub) (c : Char) : Option (RSub × List Char) :=
  if c = '\x00' ∨ c = '\r' then none else
  match r with
  | .body =>
    if c = closer k then none
    else if c = '&' then some (.ref [], [])
    else some (.body, [c])
  | .ref name =>
    if c = ';' then
      match namedRef name.reverse with
      | some ch => some (.body, [ch])
      | none => none
    else if c = '#' ∧ name = [] then some (.numStart, [])
    else if isAsciiAlnum c ∧ name.length < 8 then some (.ref (c :: name), [])
    else none
  | .numStart =>
    if c = 'x' ∨ c = 'X' then some (.hexStart, [])
    else if isAsciiDigit c then some (.num [c], [])
    else none
  | .num ds =>
    if c = ';' then
      match numRef (numVal 10 ds.reverse) with
      | some ch => some (.body, [ch])
      | none => none
    else if isAsciiDigit c ∧ ds.length < 8 then some (.num (c :: ds), [])
    else none
  | .hexStart =>
    if isHexDigit c then some (.hex [c], []) else none
  | .hex ds =>
    if c = ';' then
      match numRef (numVal 16 ds.reverse) with
      | some ch => some (.body, [ch])
      | none => none
    else if isHexDigit c ∧ ds.length < 7 then some (.hex (c :: ds), [])
    else none

/-- The mode for content of kind `k`. -/
def ctxMode (k : Kind) (tag name : List Char) (r : RSub) (acc : List Char) : Mode :=
  match k with
  | .text => .data r acc
  | .dq => .attrValue .dq tag name r acc
  | .sq => .attrValue .sq tag name r acc

/-! ## The state machine -/

/-- The end of a start tag: emit `tagEnd`, then text or raw text. -/
def closeTag (tag : List Char) (selfClosing : Bool) (pending : List Tok) :
    Except Err (List Tok × Mode) :=
  let name := String.ofList tag
  if rawTextTags.contains name then
    if selfClosing then .error (.unsupported s!"self-closing <{name}/>")
    else .ok (.tagEnd false :: pending, .rawText tag 0)
  else .ok (.tagEnd selfClosing :: pending, .data .body [])

/-- The start tag's name ends. -/
def startTagNamed (name : List Char) : Except Err (List Tok) :=
  if unsupportedTags.contains (String.ofList name) then
    .error (.unsupported s!"the element <{String.ofList name}>")
  else .ok [.startTag name]

/-- Then: the result of a step after the tokens `ts`. -/
def withToks (ts : Except Err (List Tok)) (r : List Tok → Except Err (List Tok × Mode)) :
    Except Err (List Tok × Mode) :=
  match ts with
  | .ok ts => r ts
  | .error e => .error e

/-- A step inside text or a quoted attribute value. -/
def stepCtx (k : Kind) (tag name : List Char) (r : RSub) (acc : List Char) (c : Char) :
    Except Err (List Tok × Mode) :=
  match subR k r c with
  | some (r', δ) => .ok ([], ctxMode k tag name r' (δ ++ acc))
  | none =>
    match k, r with
    | .text, .body =>
      if c = '<' then .ok ([.text acc.reverse], .tagOpen)
      else .error (.unexpectedChar c)
    | .dq, .body =>
      if c = '"' then .ok ([.attr name acc.reverse], .afterAttrQuoted tag)
      else .error (.unexpectedChar c)
    | .sq, .body =>
      if c = '\'' then .ok ([.attr name acc.reverse], .afterAttrQuoted tag)
      else .error (.unexpectedChar c)
    | _, _ => .error (.unsupported "a character reference the model does not cover")

/-- One step of the lexer. -/
def step (m : Mode) (c : Char) : Except Err (List Tok × Mode) :=
  if c = '\x00' ∨ c = '\r' then .error (.unexpectedChar c) else
  match m with
  | .data r acc => stepCtx .text [] [] r acc c
  | .attrValue k tag name r acc => stepCtx k tag name r acc c
  | .tagOpen =>
    if isAsciiAlpha c then .ok ([], .tagName [lower c])
    else if c = '/' then .ok ([], .endTagOpen)
    else if c = '!' then .ok ([], .markup)
    else .error (.unsupported "'<' not followed by a letter, '/' or '!'")
  | .endTagOpen =>
    if isAsciiAlpha c then .ok ([], .endTagName [lower c])
    else .error (.unsupported "'</' not followed by a letter")
  | .tagName name =>
    if isTagNameChar c then .ok ([], .tagName (lower c :: name))
    else if isSpace c then withToks (startTagNamed name.reverse) fun ts => .ok (ts, .beforeAttrName name.reverse)
    else if c = '/' then withToks (startTagNamed name.reverse) fun ts => .ok (ts, .selfClosing name.reverse)
    else if c = '>' then withToks (startTagNamed name.reverse) fun ts => closeTag name.reverse false ts
    else .error (.unexpectedChar c)
  | .endTagName name =>
    if isTagNameChar c then .ok ([], .endTagName (lower c :: name))
    else if c = '>' then .ok ([.endTag name.reverse], .data .body [])
    else .error (.unsupported "an end tag with attributes or spaces")
  | .beforeAttrName tag =>
    if isSpace c then .ok ([], .beforeAttrName tag)
    else if c = '/' then .ok ([], .selfClosing tag)
    else if c = '>' then closeTag tag false []
    else if isAttrNameChar c then .ok ([], .attrName tag [lower c])
    else .error (.unexpectedChar c)
  | .attrName tag name =>
    if isAttrNameChar c then .ok ([], .attrName tag (lower c :: name))
    else if isSpace c then .ok ([], .afterAttrName tag name)
    else if c = '=' then .ok ([], .beforeAttrValue tag name)
    else if c = '>' then closeTag tag false [.attr name.reverse []]
    else if c = '/' then .ok ([.attr name.reverse []], .selfClosing tag)
    else .error (.unexpectedChar c)
  | .afterAttrName tag name =>
    if isSpace c then .ok ([], .afterAttrName tag name)
    else if c = '=' then .ok ([], .beforeAttrValue tag name)
    else if c = '>' then closeTag tag false [.attr name.reverse []]
    else if c = '/' then .ok ([.attr name.reverse []], .selfClosing tag)
    else if isAttrNameChar c then .ok ([.attr name.reverse []], .attrName tag [lower c])
    else .error (.unexpectedChar c)
  | .beforeAttrValue tag name =>
    if isSpace c then .ok ([], .beforeAttrValue tag name)
    else if c = '"' then .ok ([], .attrValue .dq tag name.reverse .body [])
    else if c = '\'' then .ok ([], .attrValue .sq tag name.reverse .body [])
    else if isUnquotedChar c then .ok ([], .attrUnquoted tag name [c])
    else .error (.unexpectedChar c)
  | .attrUnquoted tag name acc =>
    if isUnquotedChar c then .ok ([], .attrUnquoted tag name (c :: acc))
    else if isSpace c then .ok ([.attr name.reverse acc.reverse], .beforeAttrName tag)
    else if c = '>' then closeTag tag false [.attr name.reverse acc.reverse]
    else .error (.unexpectedChar c)
  | .afterAttrQuoted tag =>
    if isSpace c then .ok ([], .beforeAttrName tag)
    else if c = '/' then .ok ([], .selfClosing tag)
    else if c = '>' then closeTag tag false []
    else .error (.unsupported "no space between attributes")
  | .selfClosing tag =>
    if c = '>' then closeTag tag true []
    else .error (.unexpectedChar c)
  | .markup =>
    if c = '-' then .ok ([], .commentOpen)
    else if c = 'D' ∨ c = 'd' then .ok ([], .doctype)
    else .error (.unsupported "'<!' other than a comment or a doctype")
  | .commentOpen =>
    if c = '-' then .ok ([], .comment .start)
    else .error (.unsupported "'<!-' other than a comment")
  | .comment s =>
    match s with
    | .start =>
      if c = '>' then .error (.unsupported "<!-->")
      else if c = '-' then .ok ([], .comment .startDash)
      else .ok ([], .comment .body)
    | .startDash =>
      if c = '>' then .error (.unsupported "<!--->")
      else if c = '-' then .ok ([], .comment .dashDash)
      else .ok ([], .comment .body)
    | .body => if c = '-' then .ok ([], .comment .dash) else .ok ([], .comment .body)
    | .dash => if c = '-' then .ok ([], .comment .dashDash) else .ok ([], .comment .body)
    | .dashDash =>
      if c = '>' then .ok ([.comment], .data .body [])
      else if c = '!' then .error (.unsupported "--! in a comment")
      else if c = '-' then .ok ([], .comment .dashDash)
      else .ok ([], .comment .body)
  | .doctype =>
    if c = '>' then .ok ([.doctype], .data .body [])
    else if isDoctypeChar c then .ok ([], .doctype)
    else .error (.unexpectedChar c)
  | .rawText tag k =>
    let target := ['<', '/'] ++ tag
    if k ≥ target.length then .error (.unterminated "raw text")
    else if k = 1 ∧ c = '!' ∧ tag = "script".toList then
      .error (.unsupported "<! inside a script (script data escape states)")
    else if lower c = target[k]! then
      if k + 1 = target.length then .ok ([], .rawEnd tag) else .ok ([], .rawText tag (k + 1))
    else if c = '<' then .ok ([], .rawText tag 1)
    else .ok ([], .rawText tag 0)
  | .rawEnd tag =>
    if c = '>' then .ok ([.endTag tag], .data .body [])
    else if isSpace c ∨ c = '/' then .error (.unsupported "an end tag with attributes or spaces")
    else if c = '<' then .ok ([], .rawText tag 1)
    else .ok ([], .rawText tag 0)

/-- End of input: the pending tokens, latest first. -/
def finish : Mode → Except Err (List Tok)
  | .data .body acc => .ok [.text acc.reverse]
  | .data .. => .error (.unsupported "a character reference at the end of the input")
  | .comment _ => .error (.unterminated "comment")
  | .rawText .. | .rawEnd _ => .error (.unterminated "raw text element")
  | .attrValue .. => .error (.unterminated "attribute value")
  | _ => .error (.unterminated "tag")

end LangSec.Html
