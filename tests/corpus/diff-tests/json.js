// JSON.stringify and JSON.parse with replacers, revivers and indentation (diff-tests seed).
var v = { b: [1, "two", null, true], a: { nested: 1.5 }, u: undefined, f: function () {}, n: -0 };
print(JSON.stringify(v));
print(JSON.stringify(v, null, 2));
print(JSON.stringify(v, ["a", "b"]));
print(JSON.stringify(v, function (k, x) { return typeof x === "number" ? x * 10 : x; }));
var parsed = JSON.parse('{"x": [1, 2, {"y": "z"}], "w": 1e3, "s": "\\u0041\\n"}', function (k, x) {
  return k === "w" ? x + 1 : x;
});
print(parsed.x[2].y, parsed.w, parsed.s.length, JSON.stringify(parsed));
print(JSON.stringify("\u2028\ud800"), JSON.stringify([NaN, Infinity]), JSON.stringify({ toJSON: function () { return "tj"; } }));
try { JSON.parse("{bad"); } catch (e) { print(e.name); }
var deep = {};
var cur = deep;
for (var i = 0; i < 20; i++) { cur.next = { i: i }; cur = cur.next; }
print(JSON.stringify(deep).length);
