// Why: imports can target the same pending or failed cycle through multiple paths.
// What: declaration instantiation, ordering and error identity through the module cache.
// How: a controlled promise pauses a dependency across more imports and a collection.
// expect-args: --module --nursery=8
// expect-exit: 0
// expect-stdout: module evaluation ok
function check(value, label) { if (!value) throw new Error(label); }
async function reason(path) {
    try { await import(path); } catch (error) { return error; }
    throw new Error("unexpected fulfillment");
}
globalThis.steps = [];
let resume;
globalThis.gate = new Promise(resolve => { resume = resolve; });
const root = import("./fixtures/async-root.mjs");
const leaf = import("./fixtures/async-leaf.mjs");
let settled = 0;
const pending = [];
for (let i = 0; i < 64; ++i) {
    pending.push(import("./fixtures/async-root.mjs").then(ns => { ++settled; return ns.answer; }));
}
$262.gc();
await 0;
check(!settled && steps.join() === "leaf-start", "early evaluation");
resume();
const [a, b, ...values] = await Promise.all([root, leaf, ...pending]);
check(a.answer === 42 && b.value === 41 && settled === values.length, "live import");
check(values.every(x => x === a.answer), "duplicate imports");
check(steps.join() === "leaf-start,leaf-end,root-start,root-end", "wrong order");
const error = await reason("./fixtures/async-error.mjs");
$262.gc();
check(error instanceof RangeError && error === await reason("./fixtures/async-error-child.mjs"), "cycle rejection");
globalThis.failedRuns = 0;
const failure = await reason("./fixtures/module-error.mjs");
$262.gc();
check(failure === await reason("./fixtures/module-error.mjs") && failedRuns === 1, "cached error");
const own = await import("./fixtures/module-self.mjs");
check(own.value === 2 && await selfRead === 2, "recursive import resolved early");
const thrown = await reason("./fixtures/module-self-throw.mjs");
check(thrown instanceof TypeError && thrown === await selfError, "recursive rejection");
print("module evaluation ok");
