// Smoke (L-361): reading a let binding before its declaration throws ReferenceError.
// expect-exit: 0
// expect-stdout: true
try {
    y;
    let y = 1;
} catch (e) {
    print(e instanceof ReferenceError);
}
