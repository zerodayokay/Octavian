// Why: An unboxed product can overflow int32, lose low bits or produce -0.
// What: A checksum for each group of 12,288 pairs of input words.
// How: Decode binary64 directly and concentrate one third of the inputs on
// exponents near the integer truncation boundary. Keep the call sites hot.
const storage = new ArrayBuffer(8);
const bits = new Uint32Array(storage);
const numbers = new Float64Array(storage);
let seed = 0x1188a8;
let checksum = 0;

function next() {
    let x = seed;
    x ^= x << 13;
    x ^= x >>> 17;
    x ^= x << 5;
    return seed = x | 0;
}

function truncate(x) { return x | 0; }
function masked(x, y) { return (x * y ^ y) & (x | -4); }
function product(x, y) { return x * y; }

function weights(a, b) {
    a |= 0;
    b |= 0;
    // A signed 32-bit input times 2**22 fits within 53 bits.
    const scale = 2 ** 22;
    return (a * 33 ^ b) + (a * -scale | 0) + ((scale + 1) * b | 0) + (a * (1 - scale) ^ b);
}

function add(x) { checksum = Math.imul(checksum + x | 0, 1597334677); }

function sample(a, b) {
    bits[0] = a;
    bits[1] = b;
    const x = numbers[0];
    add(truncate(x));
    add(masked(x, a));
    add(weights(a, b));
    const p = product(a % 8192, b % 8192);
    add(Object.is(p, -0) ? 0xfefa : p);
}

for (let round = 0; round < 48; ++round) {
    for (let i = 0; i < 4096; ++i) {
        const a = next(), b = next();
        sample(a, b);
        sample(b, (i << 20) | (a & 0xfffff));
        sample(a, ((1023 + (i & 127)) << 20) | (b & 0x800fffff));
    }
    print(checksum);
}
