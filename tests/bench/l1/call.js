// L1's suite: calls of a small function from one site (the call path).
function f(a, b) { return a + b; }
var s = 0;
for (var i = 0; i < 1000000; i++) s = f(s, 1) | 0;
print(s);
