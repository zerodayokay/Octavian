// Why: A species constructor can return an overlapping view of the source.
// What: Check forward slice semantics, byte-preserving moves, cross-kind set and fill.
// How: Exercise both directions across chunk boundaries and check the untouched edges.
// expect-exit: 0
// expect-stdout: species 1,1,1 3,3,3 7fc01234
// expect-stdout: ranges ok
function check(ok) {
    if (!ok) throw new Error("wrong buffer contents");
}

function alias(src, Ctor, offset) {
    src.constructor = {
        [Symbol.species]: function (length) {
            return new Ctor(src.buffer, offset, length);
        }
    };
    return src;
}
const bytes = alias(Uint8Array.of(1, 2, 3, 4), Uint8Array, 1);
const mixed = alias(Uint8Array.of(3, 4, 5, 6), Int8Array, 1);
const bits = Uint32Array.of(0x7fc01234, 0, 0);
const floats = alias(new Float32Array(bits.buffer), Float32Array, 4);
floats.slice(0, 2);
print("species", bytes.slice(0, 3).join(","), mixed.slice(0, 3).join(","), bits[2].toString(16));

const target = new Uint8Array(2);
let seen = "";
target.set({
    length: 2,
    get 0() { target.buffer.transfer(); return 1; },
    get 1() { seen += "get"; return { valueOf() { seen += " convert"; return 2; } }; }
});
check(seen === "get convert");
let threw = false;
try { target.set([]); } catch (e) { threw = e instanceof TypeError; }
check(threw);

const n = 8197;
const src = new Uint8Array(n);
for (let i = 0; i < n; ++i) src[i] = i % 251;
const dst = new Uint8Array(n + 2);
dst.set(src.subarray(2), 1);
check(dst[0] === 0 && dst[n - 1] === 0);
for (let i = 1; i < n - 1; ++i) check(dst[i] === src[i + 1]);
dst.set(src);
dst.copyWithin(3, 0, n - 3);
for (let i = 3; i < n; ++i) check(dst[i] === src[i - 3]);
dst.set(dst.subarray(3, n), 0);
for (let i = 0; i < n - 3; ++i) check(dst[i] === src[i]);
const words = Uint16Array.of(1, 2, 3, 4, 5, 6);
words.set(new Uint8Array(words.buffer, 0, 4), 1);
check(words.join(",") === "1,1,0,2,0,6");
const clamped = new Uint8ClampedArray(n + 2);
clamped.fill(2.5, 1, -1);
check(clamped[0] === 0 && clamped[1] === 2 && clamped[n] === 2 && clamped[n + 1] === 0);
clamped.set(Int8Array.of(-1, 2));
check(clamped[0] === 0 && clamped[1] === 2);
const signed = new BigInt64Array(n);
signed.fill(-17n);
check(signed[0] === -17n && signed[n - 1] === -17n);
const negativeZero = new Float64Array(n);
negativeZero.fill(-0);
check(Object.is(negativeZero[n - 1], -0));
print("ranges ok");
