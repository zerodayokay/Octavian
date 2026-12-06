// The arguments object: mapped in sloppy functions, unmapped in strict ones (diff-tests seed).
function sloppy(a, b) {
  arguments[0] = 10;
  b = 20;
  return [a, b, arguments[0], arguments[1], arguments.length].join(",");
}
function strict(a, b) {
  "use strict";
  arguments[0] = 10;
  b = 20;
  return [a, b, arguments[0], arguments[1], arguments.length].join(",");
}
print(sloppy(1, 2), strict(1, 2), sloppy(1), strict(1));

function sum() {
  var t = 0;
  for (var i = 0; i < arguments.length; i++) t += arguments[i];
  return t;
}
print(sum(), sum(1), sum(1, 2, 3, 4.5));
function count() { return arguments.length; }
print(count.apply(null, [1, 2, 3]), count.call(null, 1), count.length, sum.length);
print(Object.prototype.toString.call((function () { return arguments; })()));
try {
  (function () { "use strict"; return arguments.callee; })();
} catch (e) {
  print("callee", e.name);
}
