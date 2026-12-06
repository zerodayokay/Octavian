// Getters, setters and valueOf with side effects, and evaluation order (diff-tests seed).
var log = [];
var o = {
  _v: 1,
  get v() { log.push("get"); return this._v; },
  set v(x) { log.push("set" + x); this._v = x * 2; }
};
o.v = 3;
o.v += 1;
print(o.v, log.join(","));
var calls = 0;
var num = { valueOf: function () { calls++; return 10; } };
var str = { toString: function () { calls++; return "S"; }, valueOf: function () { calls++; return {}; } };
print(num + 1, num * 2, num > 5, "x" + str, calls);
function side(name, val) { log.push(name); return val; }
log = [];
var r = side("a", 1) + side("b", 2) * side("c", 3);
var obj = {};
obj[side("key", "k")] = side("value", 5);
print(r, log.join(","), obj.k);
var hits = 0;
var hot = { get g() { hits++; return hits; } };
var t = 0;
for (var i = 0; i < 500; i++) t += hot.g;
print(t, hits);
Object.defineProperty(hot, "g", { value: 7 });
print(hot.g, Object.getOwnPropertyDescriptor(hot, "g").writable);
