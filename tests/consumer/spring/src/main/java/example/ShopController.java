package example;

import org.springframework.web.bind.annotation.GetMapping;
import org.springframework.web.bind.annotation.RequestParam;
import org.springframework.web.bind.annotation.RestController;
import org.springframework.web.util.HtmlUtils;

/** Builds HTML with + and Spring's HtmlUtils, the way many controllers do. */
@RestController
public class ShopController {

  @GetMapping(value = "/greeting", produces = "text/html")
  public String greeting(@RequestParam String name) {
    return "<p class=\"greeting\">Welcome back, " + HtmlUtils.htmlEscape(name) + "!</p>";
  }

  @GetMapping(value = "/review", produces = "text/html")
  public String review(@RequestParam String text) {
    return "<blockquote>" + HtmlUtils.htmlEscape(text, "UTF-8") + "</blockquote>";
  }

  @GetMapping(value = "/product", produces = "text/html")
  public String product(@RequestParam String sku, @RequestParam String name) {
    return "<img src=\"/img/" + HtmlUtils.htmlEscape(sku) + ".png\" alt=\""
        + HtmlUtils.htmlEscape(name) + "\">";
  }

  @GetMapping(value = "/comment", produces = "text/html")
  public String comment(@RequestParam String text) {
    return "<div class=\"comment\">" + text + "</div>";
  }

  @GetMapping(value = "/badge", produces = "text/html")
  public String badge(@RequestParam String label) {
    return "<span class=" + HtmlUtils.htmlEscape(label) + ">new</span>";
  }

  @GetMapping(value = "/website", produces = "text/html")
  public String website(@RequestParam String url) {
    return "<a rel=\"nofollow\" href=\"" + HtmlUtils.htmlEscape(url) + "\">website</a>";
  }
}
