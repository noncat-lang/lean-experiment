import org.owasp.encoder.Encode;

/** Builds HTML for a product page with the + operator and the OWASP Java Encoder. */
public final class ProductPage {
  private ProductPage() {}

  static String title(String name) {
    return "<h1>" + Encode.forHtml(name) + "</h1>";
  }

  static String review(String text) {
    return "<p class=\"review\">" + Encode.forHtmlContent(text) + "</p>";
  }

  static String image(String alt) {
    return "<img src=\"/product.png\" alt='" + Encode.forHtmlAttribute(alt) + "'>";
  }

  static String searchLink(String query) {
    return "<a href=\"/search?q=" + Encode.forHtml(query) + "\">more like this</a>";
  }

  /** forHtmlContent does not encode quotes: wrong for an attribute value. */
  static String tooltip(String hint) {
    return "<span title=\"" + Encode.forHtmlContent(hint) + "\">?</span>";
  }

  /** forHtml in an event handler: the value is JavaScript there, not HTML. */
  static String selectButton(String id) {
    return "<button onclick=\"select('" + Encode.forHtml(id) + "')\">Select</button>";
  }
}
