// Smoke (L3-BI1): %TypedArray% and all 12 concrete TypedArray constructors, prototypes, getters, conversions, from/of, resizable AUTO tracking, and errors.
// expect-exit: 0
// expect-stdout: abstract true true 1 0 TypeError TypeError
// expect-stdout: bytes 1,1,1,2,2,4,4,2,4,8,8,8 true
// expect-stdout: getters true 8 4 2 true
// expect-stdout: kinds -128,127 255,0 0,0,2,2,255 -32768 65535 -2147483648 4294967295
// expect-stdout: floats 1.5,0 3.5,-2.25 1.25,-0.5
// expect-stdout: bigints -9007199254740993,42 18446744073709551615,0
// expect-stdout: from-of 10,20,30 2,4,6 5,10,15
// expect-stdout: auto 3 6 5 0 0 2 0 RangeError
// expect-stdout: errors TypeError TypeError RangeError TypeError
var TypedArray = Object.getPrototypeOf(Int8Array);
var eAbs1 = "ok", eAbs2 = "ok";
try { TypedArray(4); } catch (e) { eAbs1 = e.name; }
try { new TypedArray(4); } catch (e) { eAbs2 = e.name; }
print("abstract",
    typeof TypedArray === "function",
    Object.getPrototypeOf(Int8Array.prototype) === TypedArray.prototype,
    TypedArray.from.length,
    TypedArray.of.length,
    eAbs1,
    eAbs2);

var ctors = [
    Int8Array, Uint8Array, Uint8ClampedArray,
    Int16Array, Uint16Array, Int32Array, Uint32Array,
    Float16Array, Float32Array, Float64Array,
    BigInt64Array, BigUint64Array
];
var bpes = [];
var linksOk = true;
for (var i = 0; i < ctors.length; i++) {
    var C = ctors[i];
    bpes.push(C.BYTES_PER_ELEMENT);
    if (C.prototype.BYTES_PER_ELEMENT !== C.BYTES_PER_ELEMENT ||
        C.prototype.constructor !== C ||
        Object.getPrototypeOf(C) !== TypedArray ||
        Object.getPrototypeOf(C.prototype) !== TypedArray.prototype ||
        C.length !== 3) {
        linksOk = false;
    }
}
print("bytes", bpes.join(","), linksOk);

var ab = new ArrayBuffer(16);
var view = new Int32Array(ab, 4, 2);
print("getters", view.buffer === ab, view.byteLength, view.byteOffset, view.length, ArrayBuffer.isView(view));

var i8 = Int8Array.of(-128, 127);
var u8 = Uint8Array.of(-1, 256);
var u8c = Uint8ClampedArray.of(-5, 0.5, 1.5, 2.5, 300);
var i16 = Int16Array.of(-32768);
var u16 = Uint16Array.of(-1);
var i32 = Int32Array.of(-2147483648);
var u32 = Uint32Array.of(-1);
print("kinds",
    i8.join(","),
    u8.join(","),
    u8c.join(","),
    i16.join(","),
    u16.join(","),
    i32.join(","),
    u32.join(","));

var f16 = Float16Array.of(1.5, 0);
var f32 = Float32Array.of(3.5, -2.25);
var f64 = Float64Array.of(1.25, -0.5);
print("floats", f16.join(","), f32.join(","), f64.join(","));

var bi64 = BigInt64Array.of(BigInt("-9007199254740993"), BigInt(42));
var bu64 = BigUint64Array.of(BigInt(-1), BigInt(0));
print("bigints", bi64.join(","), bu64.join(","));

var fromTa = Int16Array.from(Int8Array.of(10, 20, 30));
var fromLike = Uint16Array.from({ length: 3, 0: 1, 1: 2, 2: 3 }, function (v) { return v * 2; });
var ofArr = Int32Array.of(5, 10, 15);
print("from-of", fromTa.join(","), fromLike.join(","), ofArr.join(","));

var rab = new ArrayBuffer(8, { maxByteLength: 16 });
var autoView = new Int16Array(rab, 2);
var l0 = autoView.length;
rab.resize(14);
var l1 = autoView.length;
var subAuto = autoView.subarray(1);
var subLen = subAuto.length;
rab.resize(0);
var lOob = autoView.length;
var blOob = autoView.byteLength;
rab.resize(6);
var lRegrow = autoView.length;
var subOobErr = "ok";
rab.resize(1);
try { autoView.subarray(0); } catch (e) { subOobErr = e.name; }
print("auto", l0, l1, subLen, lOob, blOob, lRegrow, subAuto.length, subOobErr);

var e1 = "ok", e2 = "ok", e3 = "ok", e4 = "ok";
try { Int32Array(4); } catch (e) { e1 = e.name; }
try { new BigInt64Array(2).set([1]); } catch (e) { e2 = e.name; }
try { new Int8Array(-1); } catch (e) { e3 = e.name; }
ab.transfer();
try { view.set([1]); } catch (e) { e4 = e.name; }
print("errors", e1, e2, e3, e4);
