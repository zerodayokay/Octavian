// Why: A hot length read must notice mutations made by calls in the loop.
// What: Change a typed view or either prototype after entering optimized code.
// How: Read at one site on both sides of the mutation and check every result.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: view loops ok
const half = 32768;
const parent = Object.getPrototypeOf(Uint8Array.prototype);
const original = Object.getOwnPropertyDescriptor(parent, "length");

function run(change, expected, v = new Uint8Array(12).subarray(2, 9)) {
    // Each run has fresh feedback for the unmodified intrinsic path.
    const count = Function("v", "limit", "change", "expected", `
        let total = 0;
        for (let i = 0; i < limit * 2; ++i) {
            if (i === limit) v = change(v);
            const n = v.length;
            if (n !== (i < limit ? 7 : expected)) throw Error("stale length " + n);
            total += n;
        }
        return total;
    `);
    if (count(v, half, change, expected) !== (7 + expected) * half) throw Error("sum");
}

run(v => { v.buffer.transfer(); return v; }, 0);
run(v => { $262.gc(); return new Uint8Array(0); }, 0);
run(v => Object.defineProperty(v, "length", {value: 41}), 41);
run(v => new Uint8Array(new SharedArrayBuffer(11)), 11);
run(v => {
    const b = new ArrayBuffer(8, {maxByteLength: 24});
    const fixed = new Uint8Array(b, 1, 7);
    b.resize(3);
    return fixed;
}, 0);
run(v => $262.createRealm().evalScript("new Uint8Array(17)"), 17);
try {
    let calls = 0;
    run(v => {
        Object.defineProperty(parent, "length", {...original, get() { ++calls; return 21; }});
        return v;
    }, 21);
    if (calls !== half) throw Error("skipped accessor");
} finally {
    Object.defineProperty(parent, "length", original);
}
try {
    run(v => {
        Object.defineProperty(Uint8Array.prototype, "length", {value: 23, configurable: true});
        return v;
    }, 23);
} finally {
    delete Uint8Array.prototype.length;
}
// Run the same call site both before and after optimization. Replacing
// the getter must be visible on return from an already familiar call.
function changeAt(i) {
    if (i === half) Object.defineProperty(parent, "length", {...original, get() { return 13; }});
}
function sumLengths(v) {
    let result = 0;
    for (let i = 0; i < 2 * half; ++i) {
        changeAt(i);
        result += v.length;
    }
    return result;
}
try {
    if (sumLengths(new Uint8Array(3)) !== half * (3 + 13)) throw Error("getter changed in loop");
} finally {
    Object.defineProperty(parent, "length", original);
}
print("view loops ok");
