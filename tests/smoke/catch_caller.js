// Smoke (L-361): a throw in a callee caught by its caller.
// expect-exit: 0
// expect-stdout: caught 7
function t() {
    throw 7;
}
try {
    t();
} catch (e) {
    print("caught " + e);
}
