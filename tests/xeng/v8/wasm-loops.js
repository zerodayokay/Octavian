// Why: Reordering independent Wasm operations must preserve loop dependencies.
// What: Generate 240 integer loops and call each one with 1,200 changing inputs.
// How: Finish each loop with a countdown and hash both surviving locals.
function compile(ops, mode) {
    const body = [
        1, 2, 127,                     // two i32 locals, x and y
        65, 17, 33, 1, 65, 11, 33, 2, // x = 17, y = 11
        3, 64, ...ops,                 // loop with no result
        32, 0, 65, mode & 1 ? 127 : 1,
        mode & 1 ? 106 : 107, 34, 0    // n = n + (-1) or n = n - 1
    ];
    if (mode & 2) body.push(65, 0, 71); // compare explicitly to zero
    body.push(13, 0, 11, 32, 1, 32, 2, 115, 11); // br_if, end, return x ^ y
    const bytes = new Uint8Array([
        0, 97, 115, 109, 1, 0, 0, 0,
        1, 6, 1, 96, 1, 127, 1, 127,    // (i32) -> i32
        3, 2, 1, 0, 7, 5, 1, 1, 102, 0, 0, // export f
        10, body.length + 2, 1, body.length, ...body
    ]);
    return new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports.f;
}

function exercise(seed) {
    function next(n) {
        seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
        return (seed >>> 8) % n;
    }
    // add, sub, mul, and, or, xor, shl, shr_s, shr_u, rotl, rotr
    const ops = [106, 107, 108, 113, 114, 115, 116, 117, 118, 119, 120];
    let hash = 123;
    for (let i = 0; i < 15; ++i) {
        const body = [];
        const count = next(3) + 1;
        for (let j = 0; j < count; ++j) {
            const id = 1 + next(2), input = next(3);
            body.push(32, id, 32, input); // local.get id, local.get input
            const steps = next(4);
            for (let k = 0; k < steps; ++k) body.push(65, next(63), ops[next(ops.length)]);
            body.push(ops[next(ops.length)], 33, id); // combine and write back
        }
        const fn = compile(body, next(4));
        for (let j = 0; j < 1200; ++j) {
            hash = Math.imul(hash, 31) ^ fn(1 + ((j * 37) & 255));
        }
        print(i, hash);
    }
}
for (let seed = 1; seed <= 16; ++seed) exercise(seed);
