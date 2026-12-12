// Why: A native address, missing call site or duplicate OSR frame makes a stack misleading.
// What: Four failures after warmup, including a constructor and an unresolved name.
// How: Compare exact lines across execution modes and search below a deep constructor.
// expect-exit: 0
// expect-stdout: compiled traces ok
function report(it) {
    if (it === 12345) return new Error("hi").stack;
    if (it === 12346) return new Map(52);
    if (it === 12347) return absent;
    if (it === 12348) return null.name;
    return it + 1;
}
function relay(x) {
    return report(x);
}
function start(v) {
    return relay(v);
}
const limit = 12345;
for (let i = 0; i < limit; ++i) start(i);
for (let i = limit; i < limit + 4; ++i) {
    let text;
    try { text = start(i); } catch(e) { text = e.stack; }
    const locations = text.split("\n").filter(x => x.includes("compiled_traces.js:"));
    const expected = [(7 + i - limit) + ":30", "14:12", "17:12", "23:18"];
    if (locations.length !== expected.length ||
        locations.some((line, j) => !line.endsWith("compiled_traces.js:" + expected[j] + ")"))) {
        throw Error(text);
    }
}
function deep(target, n) {
    if (n) return deep(target, n - 1);
    Error.captureStackTrace(target, boundary);
}
function boundary(target) { deep(target, 300); }
function top() {
    const target = {};
    boundary(target);
    if (!target.stack.includes("at top (") || target.stack.includes("at boundary (")) throw Error(target.stack);
}
top();
print("compiled traces ok");
