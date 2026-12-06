// Hot loops, shifting argument types and deep call chains (diff-tests seed; 17 4.2's forms).
function add(x, y) { return x + y; }
var r = [];
var acc = 0;
for (var i = 0; i < 2000; i++) acc = add(acc, i);
r.push(acc);
var mixed = "";
for (var j = 0; j < 30; j++) mixed = add(j % 3 === 0 ? mixed : mixed.length, j % 2 ? "a" : 1);
r.push(mixed);
r.push(add(true, 1), add(null, 1), add(undefined, 1), add([1], [2]), add({}, 1));
function l5(x) { return x * 2 + 1; }
function l4(x) { return l5(x) - 1; }
function l3(x) { return l4(x) + l4(x + 1); }
function l2(x) { return l3(x) % 1000; }
function l1(x) { return l2(x) + l2(x >> 1); }
var chain = 0;
for (var k = 0; k < 3000; k++) chain = (chain + l1(k)) | 0;
r.push(chain);
var over = 2147483600;
for (var m = 0; m < 100; m++) over += m;
r.push(over);
function poly(o) { return o.x; }
var shapes = [{ x: 1 }, { y: 2, x: 2 }, { z: 3, y: 3, x: 3 }, { w: 4, z: 4, y: 4, x: 4 }, { x: 5, v: 5 }];
var ps = 0;
for (var n = 0; n < 1000; n++) ps += poly(shapes[n % shapes.length]);
r.push(ps);
print(r.join(" "));
