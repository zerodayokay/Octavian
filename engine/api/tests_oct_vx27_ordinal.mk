// builtin function indexes (exec/builtins/table/ordinal.mk, jit/helios/low_builtin.mk): Helios O2 inlines
// `Math.floor` behind a `CheckFunction` guard on the function index it computes for the builtin (the cluster's native
// 0 plus the ordinal replayed from the generated tables), and Ray samples the call sites of the natives it names. A
// numbering that drifted from `gens.EmitInstaller`'s would make that guard accept a different native, so every answer
// is checked here against the function the freshly installed realm holds, for the three builtins the lowering knows
// and a spread of other method and function rows across the tables (first, middle and last holders), and in an agent
// restored from an app snapshot (its own `RegisterNatives` site; function objects captured before the snapshot).

import oct_exec.builtins.table
import oct_exec.runtime
import oct_heap.halo
import oct_heap.word
import oct_jit.helios
import oct_object.closure
import oct_object.realm

// The function index of the function `expr` evaluates to, or `helios.LowNoOrdinal` when it is no object.
VxOrdFnIndex(w: mut Inside, expr: str): u32 {
    v := w.Eval("vx27_ordinal.js", expr) else { return helios.LowNoOrdinal }
    if !word.IsObject(v) {
        return helios.LowNoOrdinal
    }
    h := runtime.HeapOf(mut *w.env.s)
    return closure.FunctionIndex(&h, word.RefIndex(v))
}

// True when method `name` of `holder` (reached as `expr`) is the native the replayed numbering names.
VxOrdMethod(w: mut Inside, base: u32, holder: realm.IntrinsicId, name: str, expr: str): bool {
    ord := table.NativeOrdinalOfMethod(holder, name) else { return false }
    return VxOrdFnIndex(w, expr) == w.env.natives.Index(ord) && w.env.natives.Index(ord) == base +% ord
}

// True when function intrinsic `id` (reached as `expr`) is the native the replayed numbering names.
VxOrdIntrinsic(w: mut Inside, base: u32, id: realm.IntrinsicId, expr: str): bool {
    ord := table.NativeOrdinalOfIntrinsic(id) else { return false }
    return VxOrdFnIndex(w, expr) == w.env.natives.Index(ord) && w.env.natives.Index(ord) == base +% ord
}

VxOrdBody(w: mut Inside, p: mut &Probe) {
    base := w.env.natives.Index(0)
    fi := helios.LowResolveBuiltinOrds(base)
    // The three builtins the lowering knows, as it resolves them.
    p.That(fi.floor != helios.LowNoOrdinal && VxOrdFnIndex(w, "Math.floor") == fi.floor)
    p.That(fi.push != helios.LowNoOrdinal && VxOrdFnIndex(w, "Array.prototype.push") == fi.push)
    p.That(fi.string != helios.LowNoOrdinal && VxOrdFnIndex(w, "String") == fi.string)
    // No other builtin shares their indexes.
    p.That(VxOrdFnIndex(w, "Math.ceil") != fi.floor && VxOrdFnIndex(w, "Array.prototype.pop") != fi.push)
    p.That(VxOrdFnIndex(w, "Number") != fi.string)
    // Function intrinsics (the first natives) and method rows across the property table.
    p.That(VxOrdIntrinsic(w, base, realm.IntrinsicId.Object, "Object"))
    p.That(VxOrdIntrinsic(w, base, realm.IntrinsicId.Array, "Array"))
    p.That(VxOrdIntrinsic(w, base, realm.IntrinsicId.Number, "Number"))
    p.That(VxOrdIntrinsic(w, base, realm.IntrinsicId.Boolean, "Boolean"))
    p.That(VxOrdMethod(w, base, realm.IntrinsicId.Object, "keys", "Object.keys"))
    p.That(VxOrdMethod(w, base, realm.IntrinsicId.ObjectProto, "hasOwnProperty", "Object.prototype.hasOwnProperty"))
    p.That(VxOrdMethod(w, base, realm.IntrinsicId.ArrayProto, "pop", "Array.prototype.pop"))
    p.That(VxOrdMethod(w, base, realm.IntrinsicId.ArrayProto, "indexOf", "Array.prototype.indexOf"))
    p.That(VxOrdMethod(w, base, realm.IntrinsicId.StringProto, "slice", "String.prototype.slice"))
    p.That(VxOrdMethod(w, base, realm.IntrinsicId.Math, "ceil", "Math.ceil"))
    p.That(VxOrdMethod(w, base, realm.IntrinsicId.Math, "abs", "Math.abs"))
    p.That(VxOrdMethod(w, base, realm.IntrinsicId.Math, "max", "Math.max"))
    p.That(VxOrdMethod(w, base, realm.IntrinsicId.Json, "stringify", "JSON.stringify"))
    // A row the tables do not have answers none (never a neighbour's ordinal).
    p.That(table.NativeOrdinalOfMethod(realm.IntrinsicId.Math, "noSuchMethod").IsNone())
    // An unknown native base keeps every intrinsic off.
    none_fi := helios.LowResolveBuiltinOrds(helios.LowNoOrdinal)
    p.That(none_fi.floor == helios.LowNoOrdinal && none_fi.push == helios.LowNoOrdinal && none_fi.string == helios.LowNoOrdinal)
}

test "ordinals: every replayed builtin ordinal names the function the installed realm holds" (sys: &System) {
    Assert(RunInside(sys, VxOrdBody))
}

/// Captured in the app snapshot: the three builtins as function objects the restore must remap.
const VxOrdSnapPreEval: str = "globalThis.__vxOrdFloor = Math.floor; globalThis.__vxOrdPush = Array.prototype.push; globalThis.__vxOrdString = String;"
/// The restore's hash seed (any fixed value).
const VxOrdSnapSeed: u64 = 0x5EED_0027_0027_5EED

VxOrdRestoredBody(w: mut Inside, p_ref: mut &Wave0Probe) {
    p := *p_ref
    fi := helios.LowResolveBuiltinOrds(w.env.natives.Index(0))
    p.Check(fi.floor != helios.LowNoOrdinal && fi.push != helios.LowNoOrdinal && fi.string != helios.LowNoOrdinal)
    p.Check(VxOrdFnIndex(w, "__vxOrdFloor") == fi.floor && VxOrdFnIndex(w, "Math.floor") == fi.floor)
    p.Check(VxOrdFnIndex(w, "__vxOrdPush") == fi.push && VxOrdFnIndex(w, "Array.prototype.push") == fi.push)
    p.Check(VxOrdFnIndex(w, "__vxOrdString") == fi.string && VxOrdFnIndex(w, "String") == fi.string)
    p.Check(!w.HeapLost())
}

EngineTestVxOrdRestored(e: mut Engine, sc: &Scope, ctx: &Wave0Ctx into sc) {
    _ = sc
    a := ctx.a
    p := ctx.probe
    opts := ClusterOptions.Default()
    snap := CaptureAppSnapshot(mut *e, a, opts, some(VxOrdSnapPreEval)) else {
        p.Check(false)
        return
    }
    prep := PrepareAppSnapshot(a, snap, opts) else {
        p.Check(false)
        return
    }
    var cl := e.NewCluster(a, opts) else {
        p.Check(false)
        return
    }
    defer cl.Close(mut *e)
    var p1 := p
    c1 := cl.EnterFromPreparedSnapshot(&*e, a, &prep, some(VxOrdSnapSeed), mut p1, VxOrdRestoredBody) else {
        p.Check(false)
        return
    }
    p.Check(c1.leaked_blocks == 0)
}

test "ordinals: an agent restored from an app snapshot names the same builtins" (sys: &System) {
    probe := Wave0Probe.New()
    ctx := Wave0Ctx(a: sys.arena, alloc: sys.heap.Alloc(), probe: &probe)
    opts := Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressVerifyHeap),
        coverage: 0,
        nursery_blocks: 8,
        cluster_inbox_slots: 0,
    )
    Run[&Wave0Ctx](sys.arena, sys.io, opts, &ctx, EngineTestVxOrdRestored).Must()
    Assert(probe.Passed())
}
