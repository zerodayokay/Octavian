// Smoke (L-361): array literal, push, length and index.
// expect-exit: 0
// expect-stdout: 3 3
var a = [1, 2];
a.push(3);
print("" + a.length + " " + a[2]);
