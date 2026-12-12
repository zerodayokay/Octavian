// Why: The scalar store and all three bulk paths have to round the same way.
// What: Nonzero starts and destination offsets, ragged last chunks and conversion order.
// How: Compare each result with a scalar write, including NaN and negative zero.
// expect-exit: 0
// expect-stdout: numeric windows ok
function check(input) {
    for (const T of [Int8Array, Uint8Array, Uint8ClampedArray, Int16Array, Uint16Array,
        Int32Array, Uint32Array, Float16Array, Float32Array, Float64Array]) {
        const len = input.length;
        const from = T.from(input);
        const ctor = new T(input);
        const padded = new T(len + 4);
        padded.fill(7);
        padded.subarray(1, -1).set(input, 1);
        const scalar = new T(1);
        for (let i = 0; i < len; ++i) {
            scalar[0] = input[i];
            const x = scalar[0];
            const a = from[i], b = ctor[i], c = padded[i + 2];
            // SameValue and === agree for every number except zero and NaN.
            const same = x !== 0 && x === x
                ? a === x && b === x && c === x
                : Object.is(a, x) && Object.is(b, x) && Object.is(c, x);
            if (!same) throw new Error(T.name + " at " + i + " for " + input[i]);
        }
        if (padded[0] !== 7 || padded[1] !== 7 || padded[len + 2] !== 7 || padded[len + 3] !== 7)
            throw new Error("overwrote adjacent element");
    }
}
const ints = [], doubles = [];
const edges = [-0, -Infinity, Infinity, NaN, 0.5, 1.5, 2.5, -1.5, 254.5,
    -2147483649.9, -4294967297, 4294967296.75, 2147483647.5, 9007199254740991,
    Number.MAX_VALUE, Number.MIN_VALUE, 2 ** -25, 2 ** -24, 65520, 65519.5];
for (let i = 0; i < 4113; ++i) {
    ints.push(Math.imul(i, 2654435761));
    doubles.push(edges[i % edges.length]);
}
for (let n = 0; n < 6; ++n) { ints.shift(); doubles.shift(); }
check(ints);
check(doubles);

// Exercise several full vector blocks before a wide or nonfinite lane.
// Also cover the scalar tail and the first chunk after the bailout.
for (const edge of [-2147483648, 2147483648, NaN, -Infinity, 4294967297, -0,
                    2 ** 51 - 0.25, -(2 ** 51) + 0.25, 2 ** 51, -(2 ** 51) - 1]) {
    const samples = [];
    for (let j = 0; j < 4139; ++j)
        samples.push(j === 45 ? edge : (j & 1 ? 2147483647.75 - j : j - 2147483647.5));
    check(samples);
}

const wide = [];
for (let i = 1; i < 101; ++i) {
    wide.push(2 ** 51 - i - 0.75, -(2 ** 51) + i + 0.25,
              2 ** 40 - 3 * i - 0.5, -(2 ** 32) - 5 * i - 0.875);
}
check(wide);
const changed = [1, 2, 3];
const mapped = Int16Array.from(changed, x => { changed[1] = 0; return x; });
if (mapped.join() !== "1,2,3") throw new Error("mapper ran before iteration finished");
const inherited = [4, , 6];
Object.setPrototypeOf(inherited, { __proto__: Array.prototype, 1: 5 });
if (new Uint16Array(inherited).join() !== "4,5,6") throw new Error("missed inherited index");
const ordered = [{ valueOf() { ordered[1] = 42; return 1; } }, 2];
const result = new Int32Array(2);
result.set(ordered);
if (result.join() !== "1,42") throw new Error("set read ahead of conversion");
print("numeric windows ok");
