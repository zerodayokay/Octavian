// Why: Adding an indexed setter need not change a prototype's shape.
// What: Warm a packed write and replace its next index on both prototypes.
// How: Cross growth boundaries, collect, and check the two length fields
// through writes, truncation, a shifted backing store and a failed append.
// expect-exit: 0
// expect-stdout: packed writes ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
function fill(a, start, end, offset) {
    "use strict";
    for (let i = start; i < end; ++i) a[i] = i + offset;
}
function exercise(proto) {
    const a = [];
    const n = 12000;
    fill(a, 0, n, 1);
    check(a[n - 1] === n && a.length === n, "growth");
    let hits = 0;
    Object.defineProperty(proto, n, {
        configurable: true,
        set(x) {
            check(this === a && x === n + 1, "receiver");
            ++hits;
            $262.gc();
        }
    });
    try { fill(a, n, n + 1, 1); } finally { delete proto[n]; }
    check(hits === 1 && a.length === n && !(n in a), "setter");
    fill(a, n, n + 32, 2);
    const end = a.length;
    Object.defineProperty(proto, end, {configurable: true, value: 52});
    let failed = false;
    try { fill(a, end, end + 1, 3); } catch (e) { failed = e instanceof TypeError; }
    finally { delete proto[end]; }
    check(failed && a.length === end && !(end in a), "read-only");
    a.shift();
    fill(a, a.length, end + 3, 4);
    check(a.length === end + 3 && a[end + 2] === end + 6 && a[0] === 2, "shift");
    a.length = 80;
    fill(a, 80, 4200, -5);
    fill(a, 30, 100, 1);
    check(a.length === 4200 && a[30] === 31 && a[100] === 95 && a[4199] === 4194, "reset");
}
exercise(Array.prototype);
exercise(Object.prototype);
print("packed writes ok");
