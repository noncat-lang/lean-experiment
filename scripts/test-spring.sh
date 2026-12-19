#!/usr/bin/env bash
# Integration test with a Spring Boot app (tests/consumer/spring) that builds HTML
# with + and HtmlUtils.htmlEscape. Checks the verdicts of its model
# (tests/consumer/Consumer/Spring.lean), difftests HtmlUtils against its tables,
# then starts the app and sends real requests:
#
# * each counterexample, sent to its endpoint, must give the text lake exe check
#   reports, and html5lib must see other elements or attributes than for a
#   harmless value;
# * for each proved site, attack values sent to each parameter must give exactly
#   the tree of a harmless request, with the value (as read back) in its place.
#
# Needs Maven, Java 21, and html5lib (pip install html5lib).
set -uo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
spring="$root/tests/consumer/spring"
fail=0

(cd "$spring" && mvn -q -B package -DskipTests \
  && mvn -q -B dependency:build-classpath -Dmdep.outputFile=classpath.txt) \
  || { echo "FAIL mvn package"; exit 1; }
cp="$spring/target/classes:$(cat "$spring/classpath.txt")"

cd "$root/tests/consumer"
lake build --wfail >/dev/null || { echo "FAIL lake build in tests/consumer"; exit 1; }
report=$(lake exe check --json Consumer.Spring || true)

python3 - "$report" <<'PY' || fail=1
import json, sys
got = {r["decl"].split(".")[-1]: r["status"] for r in json.loads(sys.argv[1])}
expected = {"greeting": "proved", "review": "proved", "product": "proved",
            "comment": "counterexample", "badge": "not-proved", "website": "not-proved"}
if got != expected:
    print(f"FAIL check Consumer.Spring: {got}, expected {expected}")
    sys.exit(1)
PY

expect() {
  local decl=$1 hole=$2 function=$3
  if ! lake exe difftest --max-mismatches 1 Consumer.Spring "Consumer.Spring.$decl" "$hole" -- \
      java -cp "$cp" example.Adapter "$function" >/dev/null 2>&1; then
    echo "FAIL difftest $decl hole $hole against HtmlUtils ($function)"
    fail=1
  fi
}
expect greeting 0 htmlEscape
expect review 0 htmlEscapeUtf8
expect product 0 htmlEscape
expect product 1 htmlEscape

log=$(mktemp)
java -jar "$spring/target/shop-0.1.0.jar" --server.port=0 >"$log" 2>&1 &
app=$!
trap 'kill $app 2>/dev/null; rm -f "$log"' EXIT
port=""
for _ in $(seq 1 120); do
  port=$(sed -n 's/.*Tomcat started on port \([0-9]*\).*/\1/p' "$log" | head -1)
  [ -n "$port" ] && break
  kill -0 $app 2>/dev/null || break
  sleep 0.5
done
[ -n "$port" ] || { echo "FAIL the app did not start"; cat "$log"; exit 1; }

python3 - "$port" "$report" <<'PY' || fail=1
import json, sys, urllib.parse, urllib.request
import html5lib

port, reports = sys.argv[1], json.loads(sys.argv[2])
endpoints = {"greeting": ["name"], "review": ["text"], "product": ["sku", "name"],
             "comment": ["text"], "badge": ["label"], "website": ["url"]}
attacks = ["<script>alert(1)</script>", "\" onmouseover=\"alert(1)", "' onmouseover='alert(1)",
           "&lt;b&gt;", "</p><p>", "Grüße \u2329x\u232a €", "javascript:alert(1)", ""]

def get(site, values):
    query = urllib.parse.urlencode(dict(zip(endpoints[site], values)))
    with urllib.request.urlopen(f"http://127.0.0.1:{port}/{site}?{query}") as r:
        return r.read().decode("utf-8")

def tree(html):
    frag = html5lib.parseFragment(html, namespaceHTMLElements=False)
    return [(e.tag, sorted(e.attrib.items()), e.text or "", e.tail or "") for e in frag.iter()]

def substitute(t, old, new):
    sub = lambda x: x.replace(old, new) if isinstance(x, str) else x
    return [(tag, [(k, sub(v)) for k, v in attrs], sub(text), sub(tail))
            for tag, attrs, text, tail in t]

# The sites whose model uses Html.springHtmlEscape, with its subst: HtmlUtils writes
# U+2329 and U+232A as &lang; and &rang;, which HTML reads as U+27E8 and U+27E9 today.
lossy = {"greeting", "product"}

def read_back(site, v):
    if site not in lossy:
        return v
    return v.replace("\u2329", "\u27e8").replace("\u232a", "\u27e9")

ok = True
for r in reports:
    site = r["decl"].split(".")[-1]
    holders = [f"QQQ{i}" for i in range(len(endpoints[site]))]
    base = tree(get(site, holders))
    if r["status"] == "counterexample":
        values = list(holders)
        values[r["hole"]] = r["value"]
        html = get(site, values)
        if len(holders) == 1 and html != r["query"]:
            print(f"FAIL {site}: the app gives {html!r}, check reports {r['query']!r}")
            ok = False
        if [x[:2] for x in tree(html)] == [x[:2] for x in base]:
            print(f"FAIL {site}: html5lib sees no injection in {html!r}")
            ok = False
    elif r["status"] == "proved":
        for i, holder in enumerate(holders):
            for a in attacks:
                values = list(holders)
                values[i] = a
                html = get(site, values)
                if tree(html) != substitute(base, holder, read_back(site, a)):
                    print(f"FAIL {site} hole {i}: {a!r} gives {html!r}")
                    ok = False
sys.exit(0 if ok else 1)
PY

[ "$fail" -eq 0 ] && echo "spring: all outcomes as expected"
exit "$fail"
