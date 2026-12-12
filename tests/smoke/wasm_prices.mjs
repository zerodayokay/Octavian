// Why: Embedders need Wasm exports to remain callable after a collection.
// What: Asynchronous compilation, instantiation, typed arguments and memory growth.
// How: Price a batch in Wasm, then read and extend the original memory.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: 1875
// (module (func (export "price") (param i32 i32) (result i32)
//     local.get 0 local.get 1 i32.mul) (memory (export "mem") 1 2))
const bytes = new Uint8Array([
    0,97,115,109, 1,0,0,0,
    1,7, 1,96,2,127,127,1,127,
    3,2, 1,0,
    5,4, 1,1,1,2,
    7,15, 2,5,112,114,105,99,101,0,0,3,109,101,109,2,0,
    10,9, 1,7,0,32,0,32,1,108,11
]);
if (!WebAssembly.validate(bytes)) throw new Error("invalid module");
const module = await WebAssembly.compile(bytes);
const {price, mem} = (await WebAssembly.instantiate(module)).exports;
let prices = new Int32Array(mem.buffer);
for (let i = 0; i < 5; i++) prices[i] = price(125, i + 1);
$262.gc();
if (mem.grow(1) !== 1 || prices.length !== 0) throw new Error("stale memory view");
prices = new Int32Array(mem.buffer, 0, 5);
const total = prices.reduce((a, b) => a + b, 0);
if (price(0x7fffffff, 2) !== -2 || total !== 1875) throw new Error("bad total");
print(total);
