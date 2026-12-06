// Smoke (L-361): a for loop with < summing 0..9.
// expect-exit: 0
// expect-stdout: 45
var s = 0;
for (var i = 0; i < 10; i++) {
    s = s + i;
}
print(s);
