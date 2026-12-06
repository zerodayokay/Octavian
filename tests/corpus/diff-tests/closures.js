// Closures over per-iteration bindings, shared bindings and TDZ (diff-tests seed).
var fs = [];
for (let i = 0; i < 4; i++) fs.push(function () { return i * 10; });
var gs = [];
for (var j = 0; j < 4; j++) gs.push(function () { return j; });
print(fs.map(function (f) { return f(); }).join(","), gs.map(function (g) { return g(); }).join(","));

function counter(start) {
  var n = start;
  return { inc: function () { return ++n; }, get: function () { return n; } };
}
var c1 = counter(5), c2 = counter(100);
c1.inc(); c1.inc(); c2.inc();
print(c1.get(), c2.get());

function outer() {
  var x = 1;
  function mid() {
    var y = 2;
    return function inner(z) { x += z; return x + y + z; };
  }
  return mid();
}
var f = outer();
print(f(1), f(2), f(3));

try {
  (function () { tdz; let tdz = 1; })();
} catch (e) {
  print("tdz", e.name, e instanceof ReferenceError);
}
{
  let shadow = "block";
  print(shadow);
}
const k = 7;
try { k = 8; } catch (e) { print("const", e.name); }
print(typeof shadow, k);
