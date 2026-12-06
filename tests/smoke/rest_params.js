// Smoke (L-361; L-378 Q7): rest parameters (10.2.11 step 26; CreateRest): the count, an empty rest, the elements in
// order, and an Array.
// expect-exit: 0
// expect-stdout: 2
// expect-stdout: 0 0
// expect-stdout: 3 b c d
// expect-stdout: true
function f(a, ...r) { return r.length; }
function g(...r) { return r.length + " " + r[0] + " " + r[1] + " " + r[2]; }
function h(...r) { return r instanceof Array; }
print(f(1, 2, 3));
print(f() + " " + f(1));
print(g("b", "c", "d"));
print(h());
