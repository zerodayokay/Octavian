// Smoke (L3-BI1): Atomics namespace, [Symbol.toStringTag], RMW ops, BigInt64Array, isLockFree, notify, pause, and errors.
// expect-exit: 0
// expect-stdout: meta object Atomics true true false
// expect-stdout: i32 10 10 10 15 12 12 14 4 99
// expect-stdout: bi64 10 10 15 42
// expect-stdout: waitnotify 0 undefined TypeError TypeError
// expect-stdout: errs TypeError TypeError TypeError
print("meta",
    typeof Atomics,
    Atomics[Symbol.toStringTag],
    Atomics.isLockFree(4),
    Atomics.isLockFree(8),
    Atomics.isLockFree(3));

var i32 = new Int32Array(4);
var stored = Atomics.store(i32, 0, 10);
var loaded = Atomics.load(i32, 0);
var oldAdd = Atomics.add(i32, 0, 5);
var oldSub = Atomics.sub(i32, 0, 3);
var oldAnd = Atomics.and(i32, 0, 12);
var oldOr = Atomics.or(i32, 0, 6);
var oldXor = Atomics.xor(i32, 0, 10);
var oldCex = Atomics.compareExchange(i32, 0, 4, 99);
var oldEx = Atomics.exchange(i32, 0, 77);
print("i32", stored, loaded, oldAdd, oldSub, oldAnd, oldOr, oldXor, oldCex, oldEx);

var bi64 = new BigInt64Array(2);
var biStored = Atomics.store(bi64, 0, BigInt(10));
var biOld = Atomics.add(bi64, 0, BigInt(5));
var biCur = Atomics.compareExchange(bi64, 0, BigInt(15), BigInt(42));
var biNow = Atomics.load(bi64, 0);
print("bi64", biStored.toString(), biOld.toString(), biCur.toString(), biNow.toString());

var eWait = "ok", eWaitAsync = "ok";
try { Atomics.wait(i32, 0, 0); } catch (e) { eWait = e.name; }
try { Atomics.waitAsync(i32, 0, 0); } catch (e) { eWaitAsync = e.name; }
print("waitnotify", Atomics.notify(i32, 0, 1), Atomics.pause(), eWait, eWaitAsync);

var eFloat = "ok", eClamp = "ok", ePlain = "ok";
try { Atomics.load(new Float32Array(2), 0); } catch (e) { eFloat = e.name; }
try { Atomics.load(new Uint8ClampedArray(2), 0); } catch (e) { eClamp = e.name; }
try { Atomics.load([1, 2], 0); } catch (e) { ePlain = e.name; }
print("errs", eFloat, eClamp, ePlain);
