// Why: A conversion may change a buffer after a method captures its length.
// What: Verify typed-array copying and DataView metadata across resize and transfer.
// How: Shrink on both kinds of coercion, including a view with a byte offset.
// expect-exit: 0
// expect-stdout: resized views ok
function check(ok, what) {
    if (!ok) throw new Error(what);
}
function throws(C, fn) {
    try { fn(); } catch (e) { if (e instanceof C) return; throw e; }
    throw new Error("missing " + C.name);
}
for (const T of [Int8Array, Uint8ClampedArray, Uint16Array, Int32Array, Float16Array,
                 Float32Array, Float64Array, BigInt64Array, BigUint64Array]) {
    const size = T.BYTES_PER_ELEMENT;
    const big = T === BigInt64Array || T === BigUint64Array;
    const floating = T === Float16Array || T === Float32Array || T === Float64Array;
    for (const atIndex of [true, false]) {
        const buf = new ArrayBuffer(5 * size, {maxByteLength: 6 * size});
        const src = new T(buf, size);
        src.fill(big ? 7n : 7);
        const value = big ? 9n : 9;
        let calls = 0;
        const shrink = {valueOf() { ++calls; buf.resize(3 * size); return atIndex ? -3 : value; }};
        const copy = () => atIndex ? src.with(shrink, value) : src.with(1, shrink);
        if (big) {
            throws(TypeError, copy);
        } else {
            const out = copy();
            check(out.length === 4 && out[0] === 7 && out[1] === 9, "prefix");
            for (let k = 2; k < out.length; ++k)
                check(floating ? Number.isNaN(out[k]) : out[k] === 0, "missing element");
        }
        check(calls === 1 && src.length === 2, "coerce once");
        throws(RangeError, () => src.with(1, {valueOf() { buf.resize(size); return value; }}));
    }
}
const buf = new ArrayBuffer(8, {maxByteLength: 16});
const fixed = new DataView(buf, 2, 4);
const tracking = new DataView(buf, 4);
function checkUnavailable(view) {
    check(Object.is(view.byteLength, 0) && Object.is(view.byteOffset, 0), "unavailable view");
    throws(TypeError, () => view.getUint8(0));
    throws(TypeError, () => view.setUint8(0, 1));
}
buf.resize(3);
checkUnavailable(fixed);
checkUnavailable(tracking);
buf.resize(10);
check(fixed.byteOffset === 2 && fixed.byteLength === 4, "fixed restored");
check(tracking.byteOffset === 4 && tracking.byteLength === 6, "tracking restored");
buf.transfer();
checkUnavailable(fixed);
checkUnavailable(tracking);
throws(TypeError, () => Object.getOwnPropertyDescriptor(DataView.prototype, "byteOffset").get.call({}));
const resizable = new ArrayBuffer(4, {maxByteLength: 16});
for (const a of [new Uint8Array(resizable), new Uint8Array(resizable, 0, 0), new Uint8Array(resizable, 4)]) {
    check(!Reflect.preventExtensions(a) && Object.isExtensible(a), "variable typed keys");
    throws(TypeError, () => Object.freeze(a));
    throws(TypeError, () => Object.seal(a));
}
const shared = new SharedArrayBuffer(4, {maxByteLength: 16});
check(Reflect.preventExtensions(new Uint8Array(shared, 0, 4)), "fixed shared");
check(!Reflect.preventExtensions(new Uint8Array(shared)), "tracking shared");
const a = new Uint8Array(1);
throws(TypeError, () => Object.freeze(a));
check(!Object.isExtensible(a) && !Object.isFrozen(a), "partial freeze");
check(Object.isFrozen(Object.freeze(new Uint8Array(0))), "empty typed array");
print("resized views ok");
