// Call an exported i32 multiplier from JavaScript.
const binary = new Uint8Array([
    0, 97, 115, 109, 1, 0, 0, 0,
    1, 7, 1, 96, 2, 127, 127, 1, 127,
    3, 2, 1, 0, 7, 9, 1, 5, 112, 114, 105, 99, 101, 0, 0,
    10, 9, 1, 7, 0, 32, 0, 32, 1, 108, 11
]);
const multiply = new WebAssembly.Instance(new WebAssembly.Module(binary)).exports.price;

function warmKernel(iteration) {
    const qty = 1 + (iteration & 31);
    let sum = 0;
    for (let i = 0; i < 8192; ++i) sum += multiply(i, qty);
    if (sum !== 4096 * 8191 * qty) throw new Error("i32.mul");
    return sum;
}
