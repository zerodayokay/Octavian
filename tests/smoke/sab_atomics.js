// Smoke (L6-04): SharedArrayBuffer, growable SAB, DataView/TypedArray via shared_mem, Atomics, and spec order.
// expect-exit: 0
// expect-stdout: sab_atomics ok
for (const method of ["wait", "notify", "waitAsync", "pause"]) {
    const descriptor = Object.getOwnPropertyDescriptor(Atomics, method);
    if (descriptor.enumerable || !descriptor.configurable || !descriptor.writable ||
        descriptor.value.name !== method) throw new Error("Atomics descriptor " + method);
}
var sab = new SharedArrayBuffer(16, { maxByteLength: 32 });
var dv = new DataView(sab);
dv.setUint32(1, 0x01020304, true);
var i32 = new Int32Array(sab);
Atomics.store(i32, 2, 100);
var prev = Atomics.add(i32, 2, 23);
if (prev !== 100 || Atomics.load(i32, 2) !== 123 || dv.getUint32(1, true) !== 0x01020304) {
    throw new Error("SharedArrayBuffer/Atomics mismatch");
}
sab.grow(24);
if (sab.byteLength !== 24 || i32.length !== 6) {
    throw new Error("SharedArrayBuffer grow mismatch");
}
// Overlapping >4096-element TypedArray copyWithin + with() across 4096-element chunks.
var big = new Int32Array(new SharedArrayBuffer(40000));
Atomics.store(big, 0, 10);
Atomics.store(big, 4095, 4105);
Atomics.store(big, 4096, 4106);
Atomics.store(big, 8191, 8201);
Atomics.store(big, 8999, 9009);
big.copyWithin(2, 0, 9000);
if (Atomics.load(big, 2) !== 10 || Atomics.load(big, 4097) !== 4105 || Atomics.load(big, 4098) !== 4106 || Atomics.load(big, 8193) !== 8201 || Atomics.load(big, 9001) !== 9009) {
    throw new Error("Large shared copyWithin overlap mismatch");
}
var bigCopy = big.with(0, 777);
if (bigCopy[0] !== 777 || bigCopy[2] !== 10) {
    throw new Error("Shared with() copy mismatch");
}
// ECMA-262 25.2.2.1 order: byteLength > maxByteLength throws RangeError before prototype access,
// while oversized allocation runs after OrdinaryCreateFromConstructor (prototype getter throws first).
var getterCalled = false;
var ThrowingProto = new Proxy(function () {}, {
    get: function (target, key) {
        if (key === "prototype") {
            getterCalled = true;
            throw new TypeError("proto getter");
        }
        return target[key];
    }
});
var orderErr = "";
try {
    Reflect.construct(SharedArrayBuffer, [16, { maxByteLength: 8 }], ThrowingProto);
} catch (e) {
    orderErr = e.name;
}
if (orderErr !== "RangeError" || getterCalled) {
    throw new Error("Expected RangeError before prototype getter");
}
orderErr = "";
try {
    Reflect.construct(SharedArrayBuffer, [999999999999], ThrowingProto);
} catch (e) {
    orderErr = e.name;
}
if (orderErr !== "TypeError" || !getterCalled) {
    throw new Error("Expected prototype getter TypeError before allocation RangeError");
}
if (Atomics.pause() !== undefined) {
    throw new Error("Atomics.pause return mismatch");
}
print("sab_atomics ok");
