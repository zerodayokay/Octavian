// Smoke (L-361): object literal, property add and the in operator.
// expect-exit: 0
// expect-stdout: 3 true
var o = { a: 1 };
o.b = 2;
print("" + (o.a + o.b) + " " + ("b" in o));
