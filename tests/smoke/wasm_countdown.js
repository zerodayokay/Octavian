// Why: A countdown can exit with any number of iterations left in a group.
// What: Check the live values after a backedge which swaps two locals.
// How: Compare two decrement encodings and a non-unit step with scalar JS.
// expect-exit: 0
// expect-stdout: wasm countdown ok
function countdown(step, useAdd) {
    const body = [
        1, 2, 127,                   // two i32 locals, x and y
        65, 13, 33, 2,              // y = 13
        3, 64,                       // loop
        32, 1,                       // retain the old x for y
        32, 2, 32, 0, 115,           // y ^ n
        32, 1, 106, 33, 1, 33, 2,   // x = (y ^ n) + x, y = old x
        32, 0, 65, useAdd ? 128 - step : step,
        useAdd ? 106 : 107, 34, 0,  // n -= step
        13, 0, 11,                   // continue while n != 0
        32, 1, 32, 2, 115, 11       // return x ^ y
    ];
    return compile(body);
}
function compile(body) {
    const bytes = new Uint8Array([
        0, 97, 115, 109, 1, 0, 0, 0,
        1, 6, 1, 96, 1, 127, 1, 127,
        3, 2, 1, 0, 7, 5, 1, 1, 102, 0, 0,
        10, body.length + 2, 1, body.length, ...body
    ]);
    return new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports.f;
}
for (const [step, add] of [[1, false], [1, true], [2, false]]) {
    const f = countdown(step, add);
    for (let i = 0; i < 1200; ++i) {
        const n = step * (i % 127 + 1);
        let x = 0, y = 13;
        for (let j = n; j; j -= step) {
            const old = x;
            x = ((y ^ j) + x) | 0;
            y = old;
        }
        if (f(n) !== (x ^ y)) throw Error("wrong exit at " + n);
    }
}
// Each recurrence starts at a non-neutral value. Subtraction is the
// control case where a partial result cannot be combined in reverse.
for (const [op, step] of [
    [106, (a, b) => a + b | 0], [107, (a, b) => a - b | 0],
    [108, Math.imul], [113, (a, b) => a & b], [114, (a, b) => a | b], [115, (a, b) => a ^ b],
]) {
    const body = [
        1, 1, 127, 65, 23, 33, 1,   // accumulator = 23
        3, 64,
        32, 1, 32, 0, 65, 1, 114,   // accumulator OP (n | 1)
        op, 33, 1,
        32, 0, 65, 1, 107, 34, 0,
        13, 0, 11, 32, 1, 11
    ];
    const f = compile(body);
    for (let i = 0; i < 1100; ++i) {
        let acc = 23;
        const n = 1 + (i & 127);
        for (let j = n; j; --j) acc = step(acc, j | 1);
        if (f(n) !== acc) throw Error("accumulator " + op + " at " + n);
    }
}
print("wasm countdown ok");
