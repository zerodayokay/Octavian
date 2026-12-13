// Why: Sorting and searching raw views must preserve observation order and numeric semantics.
// What: Cover every element kind, odd lengths, offset views and the shared and comparator paths.
// How: Compare against the numeric comparator, including NaN, signed zero and BigInt boundaries.
// expect-exit: 0
// expect-stdout: numeric views ok
function check(x, message) {
    if (!x) throw new Error(message);
}
function numeric(a, b) {
    if (Number.isNaN(a)) return Number.isNaN(b) ? 0 : 1;
    if (Number.isNaN(b)) return -1;
    if (a === 0 && b === 0) return Object.is(a, -0) ? (Object.is(b, -0) ? 0 : -1) : (Object.is(b, -0) ? 1 : 0);
    return a < b ? -1 : a > b ? 1 : 0;
}
function checkView(T, n, shared) {
    const size = T.BYTES_PER_ELEMENT;
    const buf = shared ? new SharedArrayBuffer((n + 2) * size) : new ArrayBuffer((n + 2) * size);
    const raw = new Uint8Array(buf);
    raw.fill(123);
    const a = new T(buf, size, n);
    const big = T === BigUint64Array || T === BigInt64Array;
    const edge = big ? [0n, -1n, 1n << 63n, (1n << 63n) - 1n, (1n << 64n) - 2n] :
                       [NaN, -0, 0, 1, -1, Infinity, -Infinity, 1.5, -0.125, 5e-324];
    for (let i = 0; i < n; ++i) {
        const x = (Math.imul(i, 747796405) ^ (i >>> 2)) | 0;
        a[i] = i % 3 ? edge[i % edge.length] : (big ? BigInt(x) * 4294967297n : x);
    }
    const orig = Array.from(a);
    const sorted = orig.slice().sort(numeric);
    const b = a.toSorted();
    check(b.buffer !== buf && b.length === n, "result shape");
    for (let i = 0; i < n; ++i) {
        check(Object.is(a[i], orig[i]), "toSorted changed input");
        check(Object.is(b[i], sorted[i]), T.name + " toSorted");
    }
    const probes = [undefined, {}, 42, 1n, 0n, -1n, 1n << 64n, -(1n << 64n), 1n << 63n, NaN, 0, -0, orig[0], orig[n - 1]];
    for (const value of probes) {
        for (const start of [-Infinity, -3, 0, 1, n, Infinity]) {
            check(a.includes(value, start) === orig.includes(value, start), "includes");
            check(a.indexOf(value, start) === orig.indexOf(value, start), "indexOf");
            check(a.lastIndexOf(value, start) === orig.lastIndexOf(value, start), "lastIndexOf");
        }
    }
    check(a.sort() === a, "sort identity");
    for (let i = 0; i < n; ++i) check(Object.is(a[i], sorted[i]), T.name + " sort");
    for (let i = 0; i < size; ++i)
        check(raw[i] === 123 && raw[raw.length - i - 1] === 123, "sibling bytes");
}
for (const T of [Uint8Array, Int8Array, Uint8ClampedArray, Int16Array, Uint16Array, Int32Array,
                 Uint32Array, Float16Array, Float32Array, Float64Array, BigInt64Array, BigUint64Array]) {
    for (const n of [0, 1, 7, 257]) checkView(T, n, false);
    checkView(T, 7, true);
}
for (const method of ["includes", "indexOf", "lastIndexOf"]) {
    const buf = new ArrayBuffer(5, {maxByteLength: 12});
    const a = new Uint8Array(buf);
    a.fill(8);
    const result = a[method](undefined, {valueOf() { buf.resize(1); return method === "lastIndexOf" ? 4 : 0; }});
    check(result === (method === "includes" ? true : -1), "shrink on fromIndex");
    const where = a[method](8, {valueOf() { buf.transfer(); return 0; }});
    check(where === (method === "includes" ? false : -1), "detach on fromIndex");
}
const a = Uint32Array.of(155, 42, 37, 0);
let calls = 0;
const descending = a.toSorted((x, y) => { ++calls; return y - x; });
check(calls > 0 && descending.join() === "155,42,37,0", "custom comparator");
const middle = new Int16Array(4099);
middle.fill(-2);
middle[0] = 255;
middle[4096] = -32768;
middle.sort();
check(middle[0] === -32768 && middle[4097] === -2 && middle[4098] === 255, "chunk boundary");
for (const T of [BigInt64Array, BigUint64Array]) {
    const ids = new T(4117).subarray(1, 4115);
    const id = T === BigInt64Array ? -(1n << 63n) : 1n << 63n;
    for (const at of [1, 5, 4099, 4100, 4112]) ids[at] = id;
    check(ids.indexOf(id, 2) === 5 && ids.indexOf(id, 6) === 4099, "first lane");
    check(ids.lastIndexOf(id, -3) === 4100 && ids.lastIndexOf(id, 4098) === 5, "last lane");
    check(ids.includes(id, 4112) && !ids.includes(id, 4113), "partial block");
    check(!ids.includes(id + (1n << 64n)) && !ids.includes(91n), "wide or missing key");
}
print("numeric views ok");
