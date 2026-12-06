// Smoke (L3-BI1): DataView constructor, buffer/byteLength/byteOffset getters, typed accessors, endianness, AUTO resize, and detached errors.
// expect-exit: 0
// expect-stdout: function 1 true true
// expect-stdout: function get byteOffset undefined false true
// expect-stdout: view true 4 16 true
// expect-stdout: ints -42 250 -1234 50000 -100000 3000000000
// expect-stdout: floats 1.5 3.5 1.25
// expect-stdout: bigints -9007199254740993 18446744073709551615
// expect-stdout: auto 4 12 8 TypeError
// expect-stdout: errors TypeError RangeError TypeError
print(typeof DataView, DataView.length, DataView.prototype.constructor === DataView,
    Object.getPrototypeOf(DataView.prototype) === Object.prototype);
var boDesc = Object.getOwnPropertyDescriptor(DataView.prototype, "byteOffset");
print(typeof boDesc.get, boDesc.get.name, boDesc.set, boDesc.enumerable, boDesc.configurable);

var ab = new ArrayBuffer(32);
var dv = new DataView(ab, 4, 16);
print("view", dv.buffer === ab, dv.byteOffset, dv.byteLength, ArrayBuffer.isView(dv));

dv.setInt8(0, -42);
dv.setUint8(1, 250);
dv.setInt16(2, -1234, true);
dv.setUint16(4, 50000, false);
dv.setInt32(6, -100000, true);
dv.setUint32(10, 3000000000, false);
print("ints", dv.getInt8(0), dv.getUint8(1), dv.getInt16(2, true), dv.getUint16(4, false),
    dv.getInt32(6, true), dv.getUint32(10, false));

dv.setFloat16(0, 1.5, true);
dv.setFloat32(2, 3.5, false);
dv.setFloat64(8, 1.25, true);
print("floats", dv.getFloat16(0, true), dv.getFloat32(2, false), dv.getFloat64(8, true));

dv.setBigInt64(0, BigInt("-9007199254740993"), true);
dv.setBigUint64(8, BigInt("18446744073709551615"), false);
print("bigints", dv.getBigInt64(0, true).toString(), dv.getBigUint64(8, false).toString());

var rab = new ArrayBuffer(8, { maxByteLength: 16 });
var autoView = new DataView(rab, 4);
var lenBefore = autoView.byteLength;
rab.resize(16);
var lenAfterGrow = autoView.byteLength;
rab.resize(12);
var lenAfterShrink = autoView.byteLength;
rab.resize(2);
var oobErr = "ok";
try { autoView.getUint8(0); } catch (e) { oobErr = e.name; }
print("auto", lenBefore, lenAfterGrow, lenAfterShrink, oobErr);

var e1 = "ok", e2 = "ok", e3 = "ok";
try { DataView(ab); } catch (e) { e1 = e.name; }
try { new DataView(ab, 64); } catch (e) { e2 = e.name; }
ab.transfer();
try { dv.getInt8(0); } catch (e) { e3 = e.name; }
print("errors", e1, e2, e3);
