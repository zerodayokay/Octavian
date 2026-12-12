// Why: Both constructed and engine-thrown errors need original source positions.
// What: UTF-16 columns, CRLF, line separators, BOM stripping and GC before formatting.
// How: Check the stack after unwinding and include an astral character before the throw.
// expect-exit: 0
// expect-stdout: positions ok
function leaf(value: number) {
    const label = "🎉"; return value === 1 ? new Error(label) : null.missing;
}
function relay(value: number) {
    return leaf(value);
}
const first = relay(1);
let second;
try { relay(0); } catch (error) { second = error; }
$262.gc();
function check(value, detail) { if (!value) throw new Error(detail); }
for (const [error, col] of [[first, 46], [second, 65]]) {
    const text = error.stack;
    check(text.includes("at leaf (tests/smoke/stack_locations.ts:7:" + col + ")"), text);
    check(text.includes("at relay (tests/smoke/stack_locations.ts:10:12)"), text);
    check(text === error.stack, "cache");
}
const fn = eval("\uFEFF(function example(){return 123;})");
check(fn.toString() === "function example(){return 123;}", fn.toString());
const generated = eval("\uFEFF\r\n\u2028\u2029new Error()");
check(generated.stack.includes("(<eval>:4:1)"), generated.stack);
print("positions ok");
