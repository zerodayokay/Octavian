// Why: A typed view can change length or lose the built-in getter while code is hot.
// What: Warm named reads, then detach, resize, shadow or replace the getter.
// How: Count getter invocations and check byte-level metadata across both GC and tier-up.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: view properties ok
function check(ok, label) { if (!ok) throw new Error(label); }
function size(v) { return v.length; }
function metadata(v, buf, n, offset) {
    check(size(v) === n, "length");
    check(v.byteLength === n * 2, "byteLength");
    check(v.byteOffset === offset, "byteOffset");
    check(v.buffer === buf, "buffer");
}
const buf = new ArrayBuffer(24);
const v = new Uint16Array(buf, 8);
for (let i = 0; i < 20000; ++i) metadata(v, buf, 8, 8);
$262.gc();
const parent = Object.getPrototypeOf(Uint16Array.prototype);
const original = Object.getOwnPropertyDescriptor(parent, "length");
let calls = 0;
try {
    Object.defineProperty(parent, "length", {...original, get() { ++calls; return 37; }});
    check(size(v) === 37 && calls === 1, "same attributes");
    Object.defineProperty(parent, "length", {...original, get: Object.getOwnPropertyDescriptor(parent, "byteLength").get});
    check(size(v) === 16, "different intrinsic");
} finally {
    Object.defineProperty(parent, "length", original);
}
metadata(v, buf, 8, 8);
Object.defineProperty(v, "length", {configurable: true, value: 71});
check(size(v) === 71, "own shadow");
delete v.length;
class View extends Uint16Array { get length() { return super.length + 1; } }
check(size(new View(buf, 8)) === 9, "subclass");
const proto = Object.create(Uint16Array.prototype, {length: {get() { ++calls; return 44; }}});
Object.setPrototypeOf(v, proto);
check(size(v) === 44 && calls === 2, "changed prototype");
Object.setPrototypeOf(v, Uint16Array.prototype);
buf.transfer();
metadata(v, buf, 0, 0);
const rab = new ArrayBuffer(24, {maxByteLength: 64});
const tracking = new Uint16Array(rab, 8);
const fixed = new Uint16Array(rab, 8, 8);
for (let i = 0; i < 4000; ++i) metadata(tracking, rab, 8, 8);
rab.resize(11);
metadata(tracking, rab, 1, 8);
metadata(fixed, rab, 0, 0);
rab.resize(42);
metadata(tracking, rab, 17, 8);
metadata(fixed, rab, 8, 8);
const sab = new SharedArrayBuffer(24, {maxByteLength: 64});
const shared = new Uint16Array(sab, 8);
metadata(shared, sab, 8, 8);
sab.grow(44);
metadata(shared, sab, 18, 8);
print("view properties ok");
