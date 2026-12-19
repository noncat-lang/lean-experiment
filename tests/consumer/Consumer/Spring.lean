import LangSec

/-!
# Model of `tests/consumer/spring/` (a Spring Boot app)

`ShopController` builds HTML with `+` and Spring's `HtmlUtils`, one site per handler:

* `greeting`: proved (`HtmlUtils.htmlEscape(s)`, which also writes named references
  such as `&auml;`: `Html.springHtmlEscape`).
* `review`: proved (`HtmlUtils.htmlEscape(s, "UTF-8")`, only `&<>"'`: `Html.htmlEscape`).
* `product`: proved (a URL path after `/img/`, and an attribute value).
* `comment`: counterexample (no escaping).
* `badge`: not proved (an unquoted attribute value: the hole is inside the tag).
* `website`: not proved (the value could choose the URL scheme).
-/

namespace Consumer.Spring

open LangSec LangSec.Core LangSec.Html

def greeting : Html.SiteSpec where
  name := "spring: ShopController.greeting"
  pre := "<p class=\"greeting\">Welcome back, "
  holes := [(.table springHtmlEscape, "!</p>")]

def review : Html.SiteSpec where
  name := "spring: ShopController.review"
  pre := "<blockquote>"
  holes := [(.table htmlEscape, "</blockquote>")]

def product : Html.SiteSpec where
  name := "spring: ShopController.product"
  pre := "<img src=\"/img/"
  holes := [(.table springHtmlEscape, ".png\" alt=\""), (.table springHtmlEscape, "\">")]

def comment : Html.SiteSpec where
  name := "spring: ShopController.comment"
  pre := "<div class=\"comment\">"
  holes := [(.raw, "</div>")]

def badge : Html.SiteSpec where
  name := "spring: ShopController.badge"
  pre := "<span class="
  holes := [(.table springHtmlEscape, ">new</span>")]

def website : Html.SiteSpec where
  name := "spring: ShopController.website"
  pre := "<a rel=\"nofollow\" href=\""
  holes := [(.table springHtmlEscape, "\">website</a>")]

end Consumer.Spring
