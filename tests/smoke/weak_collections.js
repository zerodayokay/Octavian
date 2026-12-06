// Smoke (L3-BI1): WeakMap, WeakSet, WeakRef, FinalizationRegistry, [Symbol.toStringTag], and Symbol keys.
// expect-exit: 0
// expect-stdout: ctors function 0 function 0 function 1 function 1
// expect-stdout: wm true 42 true 99 101 true undefined
// expect-stdout: ws true true true true
// expect-stdout: wr true true true
// expect-stdout: fr true true true true
// expect-stdout: tags WeakMap WeakSet WeakRef FinalizationRegistry true true true true
// expect-stdout: errs TypeError TypeError TypeError TypeError TypeError TypeError TypeError TypeError
print("ctors",
    typeof WeakMap, WeakMap.length,
    typeof WeakSet, WeakSet.length,
    typeof WeakRef, WeakRef.length,
    typeof FinalizationRegistry, FinalizationRegistry.length);

var k1 = { id: 1 };
var k2 = { id: 2 };
var wm = new WeakMap([[k1, 42]]);
wm.set(Symbol.iterator, 7);
print("wm",
    wm.has(k1),
    wm.get(k1),
    wm.has(Symbol.iterator),
    wm.getOrInsert(k2, 99),
    wm.getOrInsertComputed(k2, function () { return 555; }) + 2,
    wm.delete(k1),
    wm.get(k1));

var ws = new WeakSet([k1]);
ws.add(Symbol.dispose);
print("ws", ws.has(k1), ws.has(Symbol.dispose), ws.delete(k1), ws.has(Symbol.dispose));

var wr = new WeakRef(k2);
print("wr",
    wr.deref() === k2,
    WeakRef.prototype.constructor === WeakRef,
    Object.getPrototypeOf(WeakRef.prototype) === Object.prototype);

var token = {};
var fr = new FinalizationRegistry(function () {});
fr.register(k2, "held", token);
print("fr",
    fr.unregister(token),
    !fr.unregister(token),
    FinalizationRegistry.prototype.constructor === FinalizationRegistry,
    Object.getPrototypeOf(FinalizationRegistry.prototype) === Object.prototype);

print("tags",
    WeakMap.prototype[Symbol.toStringTag],
    WeakSet.prototype[Symbol.toStringTag],
    WeakRef.prototype[Symbol.toStringTag],
    FinalizationRegistry.prototype[Symbol.toStringTag],
    wm[Symbol.toStringTag] === "WeakMap",
    ws[Symbol.toStringTag] === "WeakSet",
    wr[Symbol.toStringTag] === "WeakRef",
    fr[Symbol.toStringTag] === "FinalizationRegistry");

var e1 = "ok", e2 = "ok", e3 = "ok", e4 = "ok", e5 = "ok", e6 = "ok", e7 = "ok", e8 = "ok";
try { WeakMap(); } catch (e) { e1 = e.name; }
try { WeakSet(); } catch (e) { e2 = e.name; }
try { WeakRef(k1); } catch (e) { e3 = e.name; }
try { FinalizationRegistry(function () {}); } catch (e) { e4 = e.name; }
try { wm.set(123, 1); } catch (e) { e5 = e.name; }
try { ws.add("str"); } catch (e) { e6 = e.name; }
try { new WeakRef(42); } catch (e) { e7 = e.name; }
try { new FinalizationRegistry(123); } catch (e) { e8 = e.name; }
print("errs", e1, e2, e3, e4, e5, e6, e7, e8);
