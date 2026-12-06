// Smoke (L-361): a getter read inside try.
// expect-exit: 0
// expect-stdout: 5
var o = { get x() { return 5; } };
try {
    print(o.x);
} catch (e) {
    print("bad");
}
