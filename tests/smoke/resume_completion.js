// Why: A thrown or returned completion must bypass the yield assignment.
// What: Check locals in a catch, a yielding finally, and an awaited return.
// How: Suspend twice on each path, collecting while a completion is pending.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: resume completion ok
function expect(step, value, done) {
    if (step.value !== value || step.done !== done) throw new Error("completion");
}
function* pair(initial) {
    let current = initial;
    try {
        current = yield 1;
    } catch (error) {
        if (current !== initial) throw new Error("catch local changed");
        current = error;
    } finally {
        yield current;
    }
    return current;
}
for (const mode of ["next", "throw", "return"]) {
    const old = {}, replacement = {};
    const it = pair(old);
    expect(it.next(), 1, false);
    expect(it[mode](replacement), mode === "return" ? old : replacement, false);
    $262.gc();
    expect(it.next(), replacement, true);
}
async function* pending(initial) {
    let current = initial;
    try {
        current = yield 1;
    } finally {
        yield current;
    }
}
async function run() {
    const old = {}, replacement = {};
    const it = pending(old);
    expect(await it.next(), 1, false);
    let calls = 0;
    const result = it.return({ then(resolve) { ++calls; resolve(replacement); } });
    expect(await result, old, false);
    $262.gc();
    expect(await it.next(), replacement, true);
    if (calls !== 1) throw new Error("return value awaited twice");
    print("resume completion ok");
}
run();
