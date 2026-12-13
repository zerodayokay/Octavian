// Why: yield* forwards a sync iterator result, while async delegation
// awaits the method result and preserves the unwrapped value slot.
// What: Result identity, accessor timing, validation and rejected return.
// How: Custom iterators run under a small nursery and collect in getters.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: delegation ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
let reads = 0;
const result = {
    get done() { $262.gc(); return false; },
    get value() { ++reads; return 17; }
};
const sync = {
    [Symbol.iterator]() { return this; },
    next() { return result; },
    throw() { return result; },
    return() { return result; }
};
function* delegate(src) { return yield* src; }
const g = delegate(sync);
for (const name of ["next", "throw", "return"]) {
    const r = g[name]();
    check(r === result && reads === 0, "forward " + name);
}
check(result.value === 17 && reads === 1, "defer");
for (const name of ["next", "throw", "return"]) {
    const it = delegate({...sync, [name]() { return 42; }});
    if (name !== "next") it.next();
    let reason;
    try { it[name](); } catch (e) { reason = e; }
    check(reason instanceof TypeError && it.next().done, "validate " + name);
}
async function* forward(src) { yield* src; }
async function run() {
    const marker = Promise.resolve(17);
    const error = {};
    const broken = Promise.resolve(42);
    Object.defineProperty(broken, "constructor", {get() { $262.gc(); throw error; }});
    let reason;
    try { await broken; } catch (e) { reason = e; }
    check(reason === error, "constructor error reaches await");
    const src = {
        [Symbol.asyncIterator]() { return this; },
        next() { return {done: false, value: marker}; },
        throw(e) {
            check(e === error, "rejected return");
            $262.gc();
            return {done: false, value: marker};
        },
        return(v) {
            check(v === 42, "return was awaited");
            return {done: true, value: marker};
        }
    };
    const g = forward(src);
    check((await g.next()).value === marker, "manual async iterator");
    check((await g.return(broken)).value === marker, "constructor error resumes throw");
    check((await g.return(Promise.reject(error))).value === marker, "throw resumption");
    const last = await g.return(Promise.resolve(42));
    check(last.done && last.value === marker, "return slot");
    let caught = 0;
    const bad = {...src, next() { return 1; }};
    try { for await (const value of bad) { break; } } catch (e) {
        if (e instanceof TypeError) ++caught;
    }
    const badClose = {...src, return() { return Promise.resolve(null); }};
    try { for await (const value of badClose) { break; } } catch (e) {
        if (e instanceof TypeError) ++caught;
    }
    check(caught === 2, "async iterator results");
}
run().then(() => print("delegation ok"), e => print("failure", e));
