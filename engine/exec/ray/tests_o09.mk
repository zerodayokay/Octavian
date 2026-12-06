// Why: Verifies Ray inline caches (`RunInEnv`), inline Ray-to-Ray calls, lazy closure `.prototype` materialization, `ToBoolean` jumps, and `WindowProxy` access checks.
// What: Seven `test` blocks covering GlobalCell ICs, mono/poly Property ICs, Dense-Array Keyed ICs, inline calls/TDZ, lazy `.prototype`, `JmpTrue`/`JmpFalse`, and `WindowProxy` GC safety.
// How: Evaluates warm-up loops, triggers shape transitions, full GC collections, and access-check hooks in a live Ray environment.

import oct_heap.cage
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.shape
import oct_object.string
import runtime

CheckEvalO09(env: mut runtime.Env, sc: &runtime.ScriptCode, a: &Arena, ck: mut string.Checks, name: str, src: str, want: word.Value) {
    v := runtime.ScriptEvaluation(env, sc, a, name, src) else {
        ck.That(false)
        return
    }
    ck.That(v == want)
}

// ============================================================================================================
// 1. GlobalCell ICs (`GetGlobal` / `SetGlobal`) + invalidation (reconfigure, delete, script lexical shadow)
// ============================================================================================================

BodyO09GlobalCellIcs(env: mut runtime.Env, sc: &runtime.ScriptCode, a: &Arena, ck: mut string.Checks): void {
    // Hot global read/write loop must hit GlobalCell ICs (not exit to NeedsEnv).
    CheckEvalO09(env, sc, a, ck, "o09_glob1.js", "var g = 0; for (var i = 0; i < 200; i++) { g = g + i; } g;", word.BoxInt32(19_900))
    ck.That(env.jobs.ray_ic.global_hits >= 400)

    // Function reading and writing a global warms its own monomorphic GlobalCell IC site.
    CheckEvalO09(env, sc, a, ck, "o09_glob2.js", "var x = 10; function readX() { return x; } function writeX(v) { 'use strict'; x = v; } var sum = 0; for (var k = 0; k < 20; k++) { writeX(k); sum += readX(); } sum;", word.BoxInt32(190))

    // Invalidation #1: reconfiguring `x` to non-writable in strict mode must NOT hit stale writable IC!
    ax := env.s.InternBytes(env.atoms, "x".AsBytes()) else {
        ck.That(false)
        return
    }
    _ = env.realm.DefineGlobalProperty(ax, word.BoxInt32(77), shape.AttrEnumerable | shape.AttrConfigurable, 0, 1) else {
        ck.That(false)
        return
    }
    CheckEvalO09(env, sc, a, ck, "o09_glob3.js", "var threw = 0; try { writeX(99); } catch (e) { threw = 1; } readX() * 10 + threw;", word.BoxInt32(771))

    // Invalidation #2: deleting a configurable global must invalidate cached read slot (throws ReferenceError).
    CheckEvalO09(env, sc, a, ck, "o09_glob4.js", "var delHit = 0; function getD() { return d; } d = 55; delHit = getD() + getD(); delHit;", word.BoxInt32(110))
    ad := env.s.InternBytes(env.atoms, "d".AsBytes()) else {
        ck.That(false)
        return
    }
    _ = env.realm.DeleteGlobalProperty(ad, 2)
    CheckEvalO09(env, sc, a, ck, "o09_glob5.js", "var refErr = 0; try { getD(); } catch (e) { refErr = 1; } refErr;", word.BoxInt32(1))

    // Invalidation #3: shadowing a global_dict binding with a later script `let` (increments script_scope.len!).
    CheckEvalO09(env, sc, a, ck, "o09_glob6.js", "sh = 1; function readSh() { return sh; } readSh() + readSh();", word.BoxInt32(2))
    CheckEvalO09(env, sc, a, ck, "o09_glob7.js", "let sh = 42; readSh() + readSh();", word.BoxInt32(84))
}

test "O09 GlobalCell ICs: live hits plus invalidation on reconfigure, delete, and lexical shadowing" (sys: &System) {
    Assert(try WithRayJsEnv(sys, BodyO09GlobalCellIcs))
}

// ============================================================================================================
// 2. Monomorphic + 4-Shape Polymorphic Property ICs, Proto Invalidation, GetNamedOpt, SlackTracker
// ============================================================================================================

BodyO09PropertyIcs(env: mut runtime.Env, sc: &runtime.ScriptCode, a: &Arena, ck: mut string.Checks): void {
    // Monomorphic + 4-shape polymorphic GetNamed / SetNamed + AddInline + GetNamedOpt + SlackTracker.
    js := "function getA(o) { return o.a; }\nfunction getOptA(o) { return o?.a; }\nfunction setA(o, v) { o.a = v; }\nfunction makePt(x, y) { var p = {}; p.x = x; p.y = y; return p; }\nvar o1 = { a: 1 };\nvar o2 = { b: 0, a: 2 };\nvar o3 = { c: 0, b: 0, a: 3 };\nvar o4 = { d: 0, c: 0, b: 0, a: 4 };\nvar sum = 0;\nfor (var i = 0; i < 40; i++) {\n  setA(o1, i); setA(o2, i + 1); setA(o3, i + 2); setA(o4, i + 3);\n  sum += getA(o1) + getA(o2) + getA(o3) + getA(o4);\n  var pt = makePt(i, i + 1);\n  sum += pt.x + pt.y;\n}\nvar optNull = getOptA(null) === undefined ? 1 : 0;\nvar optUndef = getOptA(undefined) === undefined ? 1 : 0;\nvar optHit = getOptA(o1) + getOptA(o1);\nsum * 1000 + optHit * 10 + optNull + optUndef;"
    // For i in 0..40: sum(4i+6) = 3360; sum(2i+1) = 1600; total sum = 4960; optHit = 78; optNull+optUndef = 2.
    CheckEvalO09(env, sc, a, ck, "o09_prop1.js", js, word.BoxInt32(4_960_782))
    ck.That(env.jobs.ray_ic.prop_hits >= 200)

    // Verify SlackTracker settled on `makePt`'s `{}` allocation site (after >= 7 allocations -> inline_cap == 2!).
    var settled_found := false
    for s in env.jobs.slack_sites.Items() {
        if s.valid && s.tracker.IsSettled() {
            settled_found = true
            break
        }
    }
    ck.That(settled_found)

    // Prototype-chain IC hit + invalidation when prototype mutates (adds shadowing prop / deletes prop).
    CheckEvalO09(env, sc, a, ck, "o09_proto_setup.js", "var proto = { m: 10 }; var child = {}; function readM(x) { return x.m; } 0;", word.BoxInt32(0))
    ap := env.s.InternBytes(env.atoms, "proto".AsBytes()) else {
        ck.That(false)
        return
    }
    ac := env.s.InternBytes(env.atoms, "child".AsBytes()) else {
        ck.That(false)
        return
    }
    proto_w := runtime.GenericGetGlobal(env, ap)
    child_w := runtime.GenericGetGlobal(env, ac)
    ck.That(runtime.SetPrototypeOf(env, word.RefIndex(child_w), proto_w) == word.True)
    hits_before := env.jobs.ray_ic.prop_hits
    CheckEvalO09(env, sc, a, ck, "o09_proto_hit.js", "var acc = 0; for (var i = 0; i < 10; i++) acc += readM(child); acc;", word.BoxInt32(100))
    ck.That(env.jobs.ray_ic.prop_hits > hits_before)
    // Mutating `proto.m = 25` (same layout) must return 25; deleting `proto.m` must invalidate and return undefined!
    CheckEvalO09(env, sc, a, ck, "o09_proto_mut.js", "proto.m = 25; var v1 = readM(child); delete proto.m; var v2 = readM(child) === undefined ? 1 : 0; v1 * 10 + v2;", word.BoxInt32(251))
    // Re-adding a brand-new property on prototype invalidates negative/add caches cleanly.
    CheckEvalO09(env, sc, a, ck, "o09_proto_readd.js", "proto.m = 99; readM(child);", word.BoxInt32(99))
}

test "O09 Property ICs: mono + 4-shape poly, GetNamedOpt, prototype invalidation, and SlackTracker" (sys: &System) {
    Assert(try WithRayJsEnv(sys, BodyO09PropertyIcs))
}

// ============================================================================================================
// 3. Dense-Array Keyed ICs across Int32 / Double / Ref32 / Any + Holes + Widening + TryUndictionary
// ============================================================================================================

BodyO09KeyedIcs(env: mut runtime.Env, sc: &runtime.ScriptCode, a: &Arena, ck: mut string.Checks): void {
    // Int32, Double, Ref32 (objects), Any (mixed string/int), plus widening Int32 -> Double -> Any.
    js := "function sumArr(a) { var s = 0; for (var i = 0; i < a.length; i++) s += a[i]; return s; }\nfunction incArr(a) { for (var i = 0; i < a.length; i++) a[i] = a[i] + 1; }\nvar ai = [1, 2, 3, 4];\nincArr(ai); incArr(ai);\nvar si = sumArr(ai);\nvar ad = [1.5, 2.5, 3.0, 4.0];\nincArr(ad);\nvar sd = sumArr(ad);\nvar ao = [{ v: 5 }, { v: 6 }, { v: 7 }];\nvar so = 0;\nfor (var j = 0; j < 6; j++) { var idx = j % 3; ao[idx] = { v: ao[idx].v + 1 }; so += ao[idx].v; }\nvar am = [1, 'x', true, 4];\nam[0] = 10; am[3] = 20;\nvar sm = am[0] + am[3];\n// Widening transition: Int32 -> Double -> Any\nvar aw = [1, 2, 3];\naw[1] = 2.5; aw[2] = 'z';\nvar sw = (aw[0] === 1 && aw[1] === 2.5 && aw[2] === 'z') ? 1 : 0;\n// Holey array falls through to prototype\nvar ah = [1, 2, 3];\ndelete ah[1];\nvar sh = ah[1] === undefined ? 1 : 0;\n((si * 10000) + (sd * 100) + so + sm + sw + sh) | 0;"
    // si=18, sd=15, so=45, sm=30, sw=1, sh=1 -> 181577.
    CheckEvalO09(env, sc, a, ck, "o09_keyed.js", js, word.BoxInt32(181_577))
    ck.That(env.jobs.ray_ic.keyed_hits >= 15)

    // Verify `TryUndictionary` fires on sparse->dense dictionary array write via `SetKeyed`!
    CheckEvalO09(env, sc, a, ck, "o09_undict.js", "var sparse = []; sparse[5000] = 1; delete sparse[5000]; sparse[0] = 10; sparse[1] = 20; sparse[2] = 30; sparse[0] + sparse[1] + sparse[2];", word.BoxInt32(60))
}

test "O09 Dense-Array Keyed ICs: Int32, Double, Ref32, Any, holes, widening, and TryUndictionary" (sys: &System) {
    Assert(try WithRayJsEnv(sys, BodyO09KeyedIcs))
}

// ============================================================================================================
// 4. Inline Ray-to-Ray Calls, Self-Recursion, Unwinding Across Frames, Stack Overflow, and Inline Cells/TDZ
// ============================================================================================================

BodyO09CallsAndCells(env: mut runtime.Env, sc: &runtime.ScriptCode, a: &Arena, ck: mut string.Checks): void {
    // Cross-function Ray-to-Ray calls + self-recursion (`fib`) + deep recursion > 32 inline frames.
    js_calls := "function add(a, b) { return a + b; }\nfunction fib(n) { if (n < 2) return n; return fib(n - 1) + fib(n - 2); }\nfunction sumDown(n) { if (n <= 0) return 0; return n + sumDown(n - 1); }\nvar s = 0;\nfor (var i = 0; i < 50; i++) s = add(s, i);\ns + fib(10) + sumDown(45);"
    CheckEvalO09(env, sc, a, ck, "o09_calls.js", js_calls, word.BoxInt32(2_315))
    ck.That(env.jobs.ray_ic.inline_calls >= 100)
    ck.That(env.jobs.ray_ic.inline_returns >= 100)

    // Exception unwinding across nested self-recursive AND cross-function inline Ray frames (`try`/`catch`/`finally`).
    js_exc := "var log = 0;\nfunction boom(d) {\n  try {\n    if (d === 0) throw 42;\n    return boom(d - 1);\n  } finally {\n    log += 1;\n  }\n}\nfunction outer() {\n  try { return boom(5); } catch (e) { return e * 100 + log; }\n}\nouter();"
    CheckEvalO09(env, sc, a, ck, "o09_exc.js", js_exc, word.BoxInt32(4_206))

    // Infinite recursion throws RangeError cleanly (G1 panic-free) and restores depth!
    js_ovf := "function inf() { return inf(); }\nvar caught = 0;\ntry { inf(); } catch (e) { caught = 1; }\ncaught;"
    CheckEvalO09(env, sc, a, ck, "o09_ovf.js", js_ovf, word.BoxInt32(1))

    // Inline closure capture & cell ops (`LdCapture`, `LdCell`, `StCell`, `LdCellChecked`, `StCellChecked`, `LdLocalCell`, `StLocalCell`) + TDZ!
    js_cells := "function makeCounter(start) {\n  let n = start;\n  const step = 3;\n  return function() { n = n + step; return n; };\n}\nvar c = makeCounter(10);\nvar tot = c() + c() + c();\nvar tdzCaught = 0;\ntry {\n  (function() { var r = function() { return late; }; var v = r(); let late = 5; return v; })();\n} catch (e) {\n  tdzCaught = 1;\n}\ntot * 10 + tdzCaught;"
    CheckEvalO09(env, sc, a, ck, "o09_cells.js", js_cells, word.BoxInt32(481))
}

test "O09 Inline Ray-to-Ray Calls: cross-fn, self-recursion, unwinding, stack overflow, and inline cells/TDZ" (sys: &System) {
    Assert(try WithRayJsEnv(sys, BodyO09CallsAndCells))
}

// ============================================================================================================
// 5. Lazy Closure `.prototype` Semantics + GC Safety
// ============================================================================================================

BodyO09LazyProto(env: mut runtime.Env, sc: &runtime.ScriptCode, a: &Arena, ck: mut string.Checks): void {
    // 1. Create closure `f` and inspect its raw slot 2 & lazy flag BEFORE touching `.prototype`:
    //    slot 2 holds `word.Undefined` while `OffFunctionIndex + 4` holds lazy flag `1`!
    CheckEvalO09(env, sc, a, ck, "o09_lazy0.js", "function f(a, b) { this.x = a + b; } 0;", word.BoxInt32(0))
    af := env.s.InternBytes(env.atoms, "f".AsBytes()) else {
        ck.That(false)
        return
    }
    fw := runtime.GenericGetGlobal(env, af)
    ck.That(word.IsObject(fw))
    f_idx := word.RefIndex(fw)
    f_sid := env.s.bt.CellLoadShapeId(env.s.c, f_idx, cage.ObjectHeaderBytes)
    f_rec := env.ss.GetShape(f_sid)
    f_sz := cell.ObjectCellSize(u32(f_rec.internal_words), u32(f_rec.inline_cap))
    slot2_off := cell.InlineSlotOffset(u32(f_rec.internal_words), 2)
    ck.That(env.s.bt.CellLoadValue(env.s.c, f_idx, f_sz, slot2_off) == word.Undefined)
    ck.That(env.s.bt.CellLoadRef32(env.s.c, f_idx, closure.OffCaptureCount, closure.OffFunctionIndex +% 4) == 1)

    // 2. OwnPropertyKeys preserves exact order `['length', 'name', 'prototype']` WITHOUT materializing!
    var idxs := List[u32].New(a)
    var names := List[word.Value].New(a)
    _ = runtime.OwnPropertyKeysStatus(env, f_idx, mut idxs, mut names)
    ck.That(idxs.Len() == 0 && names.Len() == 3)
    ck.That(names.Items()[0] == word.EncodeStringUnchecked(env.names.length))
    ck.That(names.Items()[1] == word.EncodeStringUnchecked(env.names.name))
    ck.That(names.Items()[2] == word.EncodeStringUnchecked(env.names.prototype))
    // Still unmaterialized after OwnPropertyKeys!
    ck.That(env.s.bt.CellLoadRef32(env.s.c, f_idx, closure.OffCaptureCount, closure.OffFunctionIndex +% 4) == 1)

    // 3. `GetOwnProperty(f, 'prototype')` materializes with exact descriptor `{writable:true, enumerable:false, configurable:false}`
    //    and `f.prototype.constructor === f`, clearing the lazy flag!
    pk_proto := prop.AtomPropertyKey(env.s.Cells(), env.names.prototype)
    desc_opt := runtime.GetOwnProperty(env, f_idx, pk_proto) else {
        ck.That(false)
        return
    }
    desc := desc_opt else {
        ck.That(false)
        return
    }
    ck.That(word.IsObject(desc.value))
    ck.That(desc.attrs == shape.AttrWritable)
    // Slot 2 is now materialized and lazy flag cleared!
    ck.That(env.s.bt.CellLoadValue(env.s.c, f_idx, f_sz, slot2_off) == desc.value)
    ck.That(env.s.bt.CellLoadRef32(env.s.c, f_idx, closure.OffCaptureCount, closure.OffFunctionIndex +% 4) == 0)

    // 4. Verify `f.prototype.constructor === f`, `new f(3, 4)`, `inst instanceof f`, custom `.prototype = ...`,
    //    explicit `.prototype = undefined` (must stay `undefined`, never re-materialize!), and `delete h.prototype`.
    js := "var p1 = f.prototype;\nvar okCtor = (p1.constructor === f && f.prototype === p1) ? 1 : 0;\nvar inst = new f(3, 4);\nvar okNew = (inst.x === 7 && (inst instanceof f)) ? 1 : 0;\nfunction g() {}\nvar custom = { tag: 9 };\ng.prototype = custom;\nvar okCustom = (g.prototype === custom && (new g()).tag === 9) ? 1 : 0;\nfunction u() {}\nu.prototype = undefined;\nvar okUndef = (u.prototype === undefined) ? 1 : 0;\nfunction h() {}\nvar okDel = (delete h.prototype) ? 0 : 1;\nvar h1 = h.prototype;\nvar okSame = (h.prototype === h1 && h1.constructor === h) ? 1 : 0;\nokCtor * 100000 + okNew * 10000 + okCustom * 1000 + okUndef * 100 + okDel * 10 + okSame;"
    CheckEvalO09(env, sc, a, ck, "o09_lazy1.js", js, word.BoxInt32(111_111))

    // 5. Verify freezing a closure BEFORE accessing `.prototype` still materializes cleanly and remains non-writable!
    CheckEvalO09(env, sc, a, ck, "o09_lazy_frz.js", "function frz() {} 0;", word.BoxInt32(0))
    afrz := env.s.InternBytes(env.atoms, "frz".AsBytes()) else {
        ck.That(false)
        return
    }
    frz_idx := word.RefIndex(runtime.GenericGetGlobal(env, afrz))
    var h := runtime.HeapOf(mut *env.s)
    _ = prop.SetIntegrity(mut h, env.ss, env.agent, frz_idx, shape.EdgeFreeze) else {
        ck.That(false)
        return
    }
    CheckEvalO09(env, sc, a, ck, "o09_lazy_frz2.js", "var fp1 = frz.prototype; var fp2 = frz.prototype; var threw = 0; try { (function() { 'use strict'; frz.prototype = {}; })(); } catch (e) { threw = 1; } ((fp1 === fp2 && fp1.constructor === frz) ? 10 : 0) + threw;", word.BoxInt32(11))
}

test "O09 Lazy Closure .prototype: deferred slot, key order, descriptor, freeze, new, and instanceof" (sys: &System) {
    Assert(try WithRayJsEnv(sys, BodyO09LazyProto))
}

// ============================================================================================================
// 6. Single-ToBoolean `JmpTrue` / `JmpFalse` Across All Value Kinds
// ============================================================================================================

BodyO09BoolJumps(env: mut runtime.Env, sc: &runtime.ScriptCode, a: &Arena, ck: mut string.Checks): void {
    var empty_mag: [0]u64 = []
    var one_mag: [1]u64 = [1]
    var h0 := runtime.HeapOf(mut *env.s)
    bi0_idx := bigint.NewBigInt(mut h0, false, empty_mag[..]) else {
        ck.That(false)
        return
    }
    var h1 := runtime.HeapOf(mut *env.s)
    bi1_idx := bigint.NewBigInt(mut h1, false, one_mag[..]) else {
        ck.That(false)
        return
    }
    abi0 := env.s.InternBytes(env.atoms, "bi0".AsBytes()) else {
        ck.That(false)
        return
    }
    abi1 := env.s.InternBytes(env.atoms, "bi1".AsBytes()) else {
        ck.That(false)
        return
    }
    _ = env.realm.DefineGlobalProperty(abi0, word.EncodeBigIntUnchecked(bi0_idx), shape.AttrWritable | shape.AttrEnumerable | shape.AttrConfigurable, 0, 1) else {
        ck.That(false)
        return
    }
    _ = env.realm.DefineGlobalProperty(abi1, word.EncodeBigIntUnchecked(bi1_idx), shape.AttrWritable | shape.AttrEnumerable | shape.AttrConfigurable, 0, 1) else {
        ck.That(false)
        return
    }
    js := "function truthy(v) { if (v) return 1; return 0; }\nfunction falsy(v) { if (!v) return 1; return 0; }\nvar score = 0;\nif (truthy(true) === 1 && falsy(true) === 0) score += 1;\nif (truthy(false) === 0 && falsy(false) === 1) score += 2;\nif (truthy(0) === 0 && truthy(-0.0) === 0 && truthy(0 / 0) === 0) score += 4;\nif (truthy(1) === 1 && truthy(-5) === 1 && truthy(0.5) === 1 && truthy(1 / 0) === 1) score += 8;\nif (truthy(null) === 0 && truthy(undefined) === 0) score += 16;\nif (truthy('') === 0 && truthy('a') === 1) score += 32;\nif (truthy({}) === 1 && truthy([]) === 1 && truthy(function(){}) === 1) score += 64;\nif (truthy(bi0) === 0 && falsy(bi0) === 1 && truthy(bi1) === 1 && falsy(bi1) === 0) score += 128;\nscore;"
    CheckEvalO09(env, sc, a, ck, "o09_bool.js", js, word.BoxInt32(255))
}

test "O09 Single-ToBoolean JmpTrue/JmpFalse across bool, int32, +/-0/NaN/Inf, null, undef, string, obj, bigint" (sys: &System) {
    Assert(try WithRayJsEnv(sys, BodyO09BoolJumps))
}

// ============================================================================================================
// 7. WindowProxy AccessCheck Enforcement in Live Ray + FullCollection GC Safety with Lazy .prototype & ICs
// ============================================================================================================

O09AccessHook(ctx: u64, caller_realm: u32, target_realm: u32, proxy_val: word.Value, target_val: word.Value): bool {
    _ = caller_realm
    _ = target_realm
    _ = proxy_val
    _ = target_val
    return ctx == 0xA110
}

BodyO09WindowProxyAndGc(env: mut runtime.Env, sc: &runtime.ScriptCode, a: &Arena, ck: mut string.Checks): void {
    // Part A: FullCollection GC safety with unmaterialized lazy `.prototype` + warmed RayIcCache!
    CheckEvalO09(env, sc, a, ck, "o09_gc0.js", "function lazyFn(x) { this.v = x; }\nvar gcnt = 0;\nvar box = { k: 5 };\nvar arr = [10, 20, 30];\nfunction warm() { gcnt += 1; return box.k + arr[1]; }\nwarm() + warm() + warm();", word.BoxInt32(75))
    runtime.RequestFullCollection(&*env)
    runtime.Safepoint(env)
    CheckEvalO09(env, sc, a, ck, "o09_gc1.js", "var w = warm(); var o = new lazyFn(42); (o.v === 42 && lazyFn.prototype.constructor === lazyFn) ? (w + gcnt) : -1;", word.BoxInt32(29))

    // Part B: WindowProxy fast IC must enforce `CheckSubspaceAccess` / `AccessCheckHooks` on EVERY hit.
    rid2 := env.realm.CreateSecondaryRealm(env.ss, none, 0x8000_0002, env.s.secret) else {
        ck.That(false)
        return
    }
    sub2 := env.realm.RealmSubspaceId(rid2) else {
        ck.That(false)
        return
    }
    win_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, word.Null, 4, 0, sub2, 0)) else {
        ck.That(false)
        return
    }
    win_rec := env.ss.GetShape(win_sid)
    var hw := runtime.HeapOf(mut *env.s)
    win_obj := closure.NewObjectCell(mut hw, win_sid, &win_rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        ck.That(false)
        return
    }
    win_val := word.EncodeObjectUnchecked(win_obj.idx)
    asec := env.s.InternBytes(env.atoms, "sec".AsBytes()) else {
        ck.That(false)
        return
    }
    _ = runtime.GenericSetNamed(env, win_val, asec, word.BoxInt32(77), true)
    wp_sid := env.ss.GetOrCreateRootShape(none, exotic.WindowProxyShapeKey(word.Null, 0, 0)) else {
        ck.That(false)
        return
    }
    wp_rec := env.ss.GetShape(wp_sid)
    var hwp := runtime.HeapOf(mut *env.s)
    wp_idx := exotic.WindowProxyAlloc(mut hwp, wp_sid, &wp_rec) else {
        ck.That(false)
        return
    }
    var hsw := runtime.HeapOf(mut *env.s)
    exotic.WindowProxySwapTarget(mut hsw, env.ss, wp_idx, win_val) else {
        ck.That(false)
        return
    }
    awp := env.s.InternBytes(env.atoms, "wp".AsBytes()) else {
        ck.That(false)
        return
    }
    _ = env.realm.DefineGlobalProperty(awp, word.EncodeObjectUnchecked(wp_idx), shape.AttrWritable | shape.AttrEnumerable | shape.AttrConfigurable, 0, 1) else {
        ck.That(false)
        return
    }
    // Same-origin (origin_key == 0): warms WindowProxy fast IC on `wp.sec` read & write!
    CheckEvalO09(env, sc, a, ck, "o09_wp_same.js", "function readSec(o) { return o.sec; } function writeSec(o, v) { o.sec = v; } writeSec(wp, 88); readSec(wp) + readSec(wp);", word.BoxInt32(176))
    // Cross-origin with denying hook: cached WindowProxy IC MUST reject and throw TypeError!
    ck.That(env.realm.SetOriginKeyIn(rid2, 99))
    env.realm.SetAccessCheckHook(some(O09AccessHook), 0xDEAD)
    CheckEvalO09(env, sc, a, ck, "o09_wp_deny.js", "var r = 0; try { readSec(wp); } catch (e) { r += 1; } try { writeSec(wp, 123); } catch (e) { r += 10; } r;", word.BoxInt32(11))
    // Cross-origin with allowing hook: resumes working cleanly (and `sec` was not overwritten to 123)!
    env.realm.SetAccessCheckHook(some(O09AccessHook), 0xA110)
    CheckEvalO09(env, sc, a, ck, "o09_wp_allow.js", "readSec(wp);", word.BoxInt32(88))
}

test "O09 WindowProxy AccessCheck enforcement in live Ray and FullCollection GC safety with lazy .prototype" (sys: &System) {
    Assert(try WithRayJsEnv(sys, BodyO09WindowProxyAndGc))
}
