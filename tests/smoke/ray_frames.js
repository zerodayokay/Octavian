// Why: Returning from native calls must resume the right verified instruction stream.
// What: Force eviction, alternate large and small functions, then re-enter during GC.
// How: Give each function distinct constants, exceptions and strict-mode expectations.
// expect-args: --nursery=8 --config=ray
// expect-exit: 0
// expect-stdout: ray frames ok
const functions = [];
const count = 9;
const marker = {};
let visits = 0;
function make(index) {
    const strict = index % 2 !== 0;
    const size = index % 3 === 0 ? 1 : 90 + index;
    const lines = [strict ? '"use strict";' : "", "let sum = 0;"];
    for (let j = 1; j <= size; ++j) lines.push("sum += " + j + ";");
    lines.push("if (sum !== " + (size * (size + 1) / 2) + ") throw Error('constant');",
        "if ((this === undefined) !== " + strict + ") throw Error('strict');",
        "if (depth === 0) { $262.gc(); throw marker; }",
        "try { return call(depth - 1) + " + index + "; }",
        "catch (e) { if (depth !== 1 || e !== marker) throw e; return " + index + "; }",
        "finally { report(" + index + "); }");
    return Function("depth", "call", "marker", "report", lines.join("\n"));
}
for (let i = 0; i < count; ++i) functions.push(make(i));
function report() { ++visits; }
function call(depth) {
    const fn = functions[depth % count];
    return fn(depth, call, marker, report);
}
for (let round = 1; round <= 6; ++round) {
    const depth = round * count;
    visits = 0;
    const expected = round * count * (count - 1) / 2;
    if (call(depth) !== expected || visits !== depth) throw Error("unwind");
}
print("ray frames ok");
