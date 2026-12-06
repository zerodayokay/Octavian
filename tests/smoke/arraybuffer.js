// Smoke (L3-BI1): ArrayBuffer constructor, getters, isView, resize, slice, transfer, and transferToFixedLength.
// expect-exit: 0
// expect-stdout: function 1 true true 1
// expect-stdout: function get byteLength undefined false true
// expect-stdout: fixed 8 8 false false false
// expect-stdout: resizable 4 16 true 10 4 false
// expect-stdout: transfer true 0 12 true
// expect-stdout: fixed-tx true 0 6 false
// expect-stdout: errors TypeError RangeError RangeError TypeError
print(typeof ArrayBuffer, ArrayBuffer.length, ArrayBuffer.prototype.constructor === ArrayBuffer,
    Object.getPrototypeOf(ArrayBuffer.prototype) === Object.prototype, ArrayBuffer.isView.length);
var blDesc = Object.getOwnPropertyDescriptor(ArrayBuffer.prototype, "byteLength");
print(typeof blDesc.get, blDesc.get.name, blDesc.set, blDesc.enumerable, blDesc.configurable);

var ab = new ArrayBuffer(8);
print("fixed", ab.byteLength, ab.maxByteLength, ab.resizable, ab.detached, ArrayBuffer.isView(ab));

var rab = new ArrayBuffer(4, { maxByteLength: 16 });
rab.resize(10);
var sliced = rab.slice(2, 6);
print("resizable", new ArrayBuffer(4, { maxByteLength: 16 }).byteLength, rab.maxByteLength, rab.resizable,
    rab.byteLength, sliced.byteLength, sliced.resizable);

var tx = rab.transfer(12);
print("transfer", rab.detached, rab.byteLength, tx.byteLength, tx.resizable);

var txFixed = tx.transferToFixedLength(6);
print("fixed-tx", tx.detached, tx.byteLength, txFixed.byteLength, txFixed.resizable);

var e1 = "ok", e2 = "ok", e3 = "ok", e4 = "ok";
try { ArrayBuffer(4); } catch (e) { e1 = e.name; }
try { new ArrayBuffer(-1); } catch (e) { e2 = e.name; }
try { new ArrayBuffer(4, { maxByteLength: 8 }).resize(12); } catch (e) { e3 = e.name; }
try { rab.resize(4); } catch (e) { e4 = e.name; }
print("errors", e1, e2, e3, e4);
