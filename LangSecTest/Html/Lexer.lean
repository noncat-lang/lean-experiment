import LangSec.Html.Lang

/-!
# Tests for the HTML tokenizer model

WHATWG HTML, 13.2.5 Tokenization; 13.2.5.72 Character reference state.
-/

namespace LangSecTest.Html

open LangSec.Html

def t (s : String) : Tok := .text s.toList
def st (s : String) : Tok := .startTag s.toList
def et (s : String) : Tok := .endTag s.toList
def av (n v : String) : Tok := .attr n.toList v.toList

def lexesTo (s : String) (toks : List Tok) : Bool :=
  match lex s with
  | .ok r => r == toks
  | .error _ => false

def fails (s : String) : Bool :=
  match lex s with
  | .error _ => true
  | .ok _ => false

-- Text and tags; a text token before every `<` and at the end.
#guard lexesTo "<p>Hi</p>" [t "", st "p", .tagEnd false, t "Hi", et "p", t ""]
#guard lexesTo "a<br/>b" [t "a", st "br", .tagEnd true, t "b"]
#guard lexesTo "<P CLASS=x>" [t "", st "p", av "class" "x", .tagEnd false, t ""]

-- Attributes: quoted, unquoted, without value; spaces around `=`.
#guard lexesTo "<a href=\"/x\" title='y' hidden id = z>"
  [t "", st "a", av "href" "/x", av "title" "y", av "hidden" "", av "id" "z", .tagEnd false, t ""]
#guard lexesTo "<a title=\"it's\">" [t "", st "a", av "title" "it's", .tagEnd false, t ""]
#guard lexesTo "<a title='say \"hi\"'>" [t "", st "a", av "title" "say \"hi\"", .tagEnd false, t ""]
#guard lexesTo "<a title=\"a>b\">" [t "", st "a", av "title" "a>b", .tagEnd false, t ""]

-- Character references (13.2.5.72).
#guard lexesTo "&lt;&gt;&amp;&quot;&apos;&#39;&#x27;&#X41;" [t "<>&\"'''A"]
#guard lexesTo "<a title=\"&quot;&amp;\">" [t "", st "a", av "title" "\"&", .tagEnd false, t ""]
#guard fails "Tom & Jerry"
#guard fails "&amp"
-- HTML 4.01 names are covered; names only HTML5 has, and unknown ones, are not.
#guard lexesTo "&copy;&auml;&thetasym;&diams;" [t "©ä\u03d1\u2666"]
#guard lexesTo "<a title='&euro;'>" [t "", st "a", av "title" "€", .tagEnd false, t ""]
#guard fails "&bigstar;"
#guard fails "&auml"
#guard fails "&Auml2;"
#guard fails "&#0;"
#guard fails "&#128;"
#guard fails "&#xD800;"

-- Comments and doctype.
#guard lexesTo "<!-- a -- b -->x" [t "", .comment, t "x"]
#guard lexesTo "<!---->" [t "", .comment, t ""]
#guard lexesTo "<!DOCTYPE html><p>" [t "", .doctype, t "", st "p", .tagEnd false, t ""]
#guard fails "<!-->"
#guard fails "<!--->"
#guard fails "<!-- a --!>"
#guard fails "<![CDATA[x]]>"

-- Raw text elements: the content is skipped up to the end tag.
#guard lexesTo "<script>if (a<b) x='</p>'</script>"
  [t "", st "script", .tagEnd false, et "script", t ""]
#guard lexesTo "<style>a{}</STYLE>" [t "", st "style", .tagEnd false, et "style", t ""]
#guard lexesTo "<title>a &amp; <b></title>" [t "", st "title", .tagEnd false, et "title", t ""]
#guard fails "<script><!--<script></script>"
#guard fails "<script/>"
#guard fails "<script>x"
#guard fails "<svg><p>"
#guard fails "<plaintext>"

-- `<` must start a tag; end tags have no attributes.
#guard fails "a < b"
#guard fails "<p>a</p x>"
#guard fails "</ p>"

-- NUL and CR.
#guard fails "a\x00b"
#guard fails "a\rb"

-- Unterminated.
#guard fails "<a href=\"x"
#guard fails "<p"
#guard fails "<!-- x"
