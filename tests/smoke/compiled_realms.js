// Why: a compiled callback can alternate between calls from two realms.
// What: the global environment, receiver and exceptions belong to the callee.
// How: cross the compilation threshold in both directions with conflicting
// global names and verify the caller is restored on return and on throw.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: compiled realms ok
const home = globalThis;
const other = $262.createRealm().global;
const token = 42;
const abroad = other.eval(`
    const token = 77;
    (function abroad(f, shouldThrow) {
        if (this !== globalThis || token !== 77) throw Error("foreign globals");
        const result = f(shouldThrow);
        return result + token;
    })
`);
function probe(shouldThrow) {
    if (this !== home) throw Error("callback receiver");
    if (shouldThrow) throw new RangeError("callback");
    return token;
}
function local() { return probe(false); }
for (let i = 0; i < 6000; ++i) {
    if (i % 500 === 0) $262.gc();
    if (local() !== 42 || abroad(probe, false) !== 119) throw Error("callback globals");
    if (i % 250 === 0) {
        let reason;
        try { abroad(probe, true); } catch (e) { reason = e; }
        if (!(reason instanceof RangeError) || reason instanceof other.RangeError) throw Error("wrong error realm");
        if (globalThis !== home || token !== 42) throw Error("restore on throw");
    }
}
print("compiled realms ok");
