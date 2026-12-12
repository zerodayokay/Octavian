// Why: Generator.return can interrupt a destructuring target or initializer.
// What: Close unfinished iterators in nested order exactly once on every exit.
// How: Suspend two patterns, collect, and resume by returning or throwing.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: pattern close ok
function check(ok, what) {
    if (!ok) throw new Error(what);
}
const events = [];
const cleanupError = new Error("cleanup");
function iterator(label, value, behavior) {
    return {
        [Symbol.iterator]() { return this; },
        next() { return {done: behavior === "done", value}; },
        return() {
            events.push(label);
            $262.gc();
            if (behavior === "throw") throw cleanupError;
            if (behavior === "bad") return null;
            return {};
        }
    };
}
function* unpack(mode) {
    try {
        let [[value = yield "pause"]] = iterator("outer", iterator("inner", undefined, mode));
        return value;
    } finally {
        events.push("finally");
    }
}
function test(mode, action, expected) {
    events.length = 0;
    const g = unpack(mode);
    check(g.next().value === "pause", "pause");
    $262.gc();
    let result, error;
    try { result = g[action](17); } catch (e) { error = e; }
    if (action === "throw") check(error === 17, "throw priority");
    else if (mode === "throw") check(error === cleanupError, "cleanup priority");
    else if (mode === "bad") check(error instanceof TypeError, "return object");
    else check(!error && result.done && result.value === 17, "completion");
    check(g.next().done && events.join() === expected, mode + " " + action + " " + events.join());
}
for (const action of ["return", "throw", "next"]) {
    for (const mode of ["normal", "throw", "bad", "done"]) {
        test(mode, action, mode === "done" ? "outer,finally" : "inner,outer,finally");
    }
}
print("pattern close ok");
