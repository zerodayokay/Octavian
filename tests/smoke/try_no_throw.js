// Smoke (L-361): a try block that does not throw.
// expect-exit: 0
// expect-stdout: 1
try {
    print(1);
} catch (e) {
    print("bad");
}
