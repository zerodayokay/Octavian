// Smoke (L-361): throw and catch an Error.
// expect-exit: 0
// expect-stdout: boom
try {
    throw new Error("boom");
} catch (e) {
    print(e.message);
}
