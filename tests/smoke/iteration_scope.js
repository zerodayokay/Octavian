// Why: The loop head has uninitialized bindings while its right side runs.
// What: Closures and direct eval observe the correct binding before and during iteration.
// How: Escape a closure from the head, then collect between per-iteration reads.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: iteration scope ok
function check(ok, what) {
    if (!ok) throw new Error(what);
}
function tdz(f) {
    try { f(); } catch (e) {
        if (e instanceof ReferenceError) return;
        throw e;
    }
    throw new Error("missing TDZ");
}
const x = 8;
tdz(() => { for (let x of [x]) {} });
tdz(() => { for (const [x] of [[x]]) {} });
tdz(() => { for (let x in {[x]: 3}) {} });
tdz(() => { for (const x of eval("[x]")) {} });
function captures() {
    let before, direct;
    const reads = [];
    for (let x of (before = () => x, direct = () => eval("x"), [2, 4, 6])) {
        check(eval("x") === x, "body");
        eval("x++");
        reads.push(() => eval("x"));
    }
    $262.gc();
    tdz(before);
    tdz(direct);
    check(reads.map(f => f()).join() === "3,5,7", "of");
    const keys = [];
    for (const x in {p: 1, q: 1}) keys.push(() => eval("x"));
    check(keys.map(f => f()).join() === "p,q", "in");
    const counters = [];
    for (let j = 0; j < 3; ++j) counters.push(() => eval("j"));
    check(counters.map(f => f()).join() === "0,1,2", "counter");
}
captures();
check(x === 8, "outer");
print("iteration scope ok");
