// Smoke (L-361): a named function expression calls itself by its own name.
// expect-exit: 0
// expect-stdout: 5
var f = function g(n) { return n ? g(n - 1) + 1 : 0; };
print(f(5));
