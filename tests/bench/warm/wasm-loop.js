// Compute n + (n - 1) + ... + 1 inside Wasm. One JS call per loop.
const binary = new Uint8Array([
    0, 97, 115, 109, 1, 0, 0, 0,
    1, 6, 1, 96, 1, 127, 1, 127,
    3, 2, 1, 0, 7, 7, 1, 3, 115, 117, 109, 0, 0,
    10, 27, 1, 25, 1, 1, 127,
    3, 64,                     // loop
    32, 1, 32, 0, 106, 33, 1, // total += n
    32, 0, 65, 1, 107, 34, 0, // --n
    13, 0, 11,                // br_if 0, end
    32, 1, 11                 // total
]);
const sumTo = new WebAssembly.Instance(new WebAssembly.Module(binary)).exports.sum;

function warmKernel(iteration) {
    const n = 32768 + (iteration & 4095);
    const sum = sumTo(n);
    if (sum !== n * (n + 1) / 2) throw new Error("sum");
    return sum;
}
