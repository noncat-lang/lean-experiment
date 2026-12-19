import LangSec

/-!
# Model of `tests/consumer/java/ProductPage.java`

HTML built with `+` in Java, with the OWASP Java Encoder (`org.owasp.encoder.Encode`)
instead of a hand-written escaper. LangSec has its encoders as tables
(`Html.owaspForHtml`, `Html.owaspForHtmlContent`, `Html.owaspForHtmlAttribute`); they
write a space for control characters, which the tables say with `subst`.

* `title`, `review`, `image`, `searchLink`: proved.
* `tooltip`: counterexample (`forHtmlContent` leaves `"` alone, in an attribute value).
* `selectButton`: not proved (an event handler: the value is JavaScript there).
-/

namespace Consumer.JavaOwasp

open LangSec LangSec.Core LangSec.Html

def title : Html.SiteSpec where
  name := "consumer: ProductPage.title"
  pre := "<h1>"
  holes := [(.table owaspForHtml, "</h1>")]

def review : Html.SiteSpec where
  name := "consumer: ProductPage.review"
  pre := "<p class=\"review\">"
  holes := [(.table owaspForHtmlContent, "</p>")]

def image : Html.SiteSpec where
  name := "consumer: ProductPage.image"
  pre := "<img src=\"/product.png\" alt='"
  holes := [(.table owaspForHtmlAttribute, "'>")]

def searchLink : Html.SiteSpec where
  name := "consumer: ProductPage.searchLink"
  pre := "<a href=\"/search?q="
  holes := [(.table owaspForHtml, "\">more like this</a>")]

def tooltip : Html.SiteSpec where
  name := "consumer: ProductPage.tooltip"
  pre := "<span title=\""
  holes := [(.table owaspForHtmlContent, "\">?</span>")]

def selectButton : Html.SiteSpec where
  name := "consumer: ProductPage.selectButton"
  pre := "<button onclick=\"select('"
  holes := [(.table owaspForHtml, "')\">Select</button>")]

end Consumer.JavaOwasp
