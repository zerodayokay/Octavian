// Why: checking binaries expose octavian.test.* JS natives and shared heap/stress helpers unavailable in shipping builds.
// What: OctTestSentinel, Layer, GcKind, ParseGcKind, ElementsKindName, TierName, TriggerGc, VerifyHeapEnv, ShapeOfValue, ElementsKindOfValue, TierOfValue, SetStressHook, OctTestNatives, InstallOctTestWith/Standalone, DefaultCheckOptions, and VerifyInsideClean.
// How: installs checking-only native functions onto a realm global and converts stress flags into octavian.Options.

import octavian
import oct_exec.runtime
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.verify
import oct_heap.walk
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_platform.vm
import stress

/// Sentinel identifying `oct_checking.octtest` in checking binaries.
export const OctTestSentinel: str = "OCT_CHECKING_OCTTEST_L3_54"

/// Layer witness connecting `octavian` and `oct_checking.stress`.
export Layer(): int {
    return 1 + octavian.Layer() + stress.Layer()
}

/// Collection kind argument accepted by `octavian.test.gc(kind)`.
export enum GcKind {
    /// Collect the agent's nursery only.
    Nursery
    /// Request and run a full old-space collection.
    Full
    /// Run a full collection with `StressEvacuateAll` active for this collection.
    Evacuate
}

/// Parses `"nursery"`, `"full"`, or `"evacuate"`; returns `none` on any other string (G1).
export ParseGcKind(name: str): ?GcKind {
    return match name {
        "nursery" { some(GcKind.Nursery) }
        "full" { some(GcKind.Full) }
        "evacuate" { some(GcKind.Evacuate) }
        _ { none }
    }
}

/// Returns the canonical human-readable name for elements kind `kind` (E4).
export ElementsKindName(kind: u8): str {
    k := kind & cage.KindMask
    if k == elements.KindPackedInt32 { return "PackedInt32" }
    if k == elements.KindHoleyInt32 { return "HoleyInt32" }
    if k == elements.KindPackedDouble { return "PackedDouble" }
    if k == elements.KindHoleyDouble { return "HoleyDouble" }
    if k == elements.KindPackedRef32 { return "PackedRef32" }
    if k == elements.KindHoleyRef32 { return "HoleyRef32" }
    if k == elements.KindPackedAny { return "PackedAny" }
    if k == elements.KindHoleyAny { return "HoleyAny" }
    if k == elements.KindDictionary { return "Dictionary" }
    if k == elements.KindMappedArguments { return "MappedArguments" }
    if k == elements.KindStringWrapper { return "StringWrapper" }
    if k == elements.KindNone { return "None" }
    if k >= elements.KindTypedFirst && k <= elements.KindTypedLast {
        return "TypedArray"
    }
    return "Unknown"
}

/// Returns the canonical tier name for a `CodeTable` entry kind.
export TierName(code_kind: u8): str {
    if code_kind == trusted.CodeKindRay { return "ray" }
    if code_kind == trusted.CodeKindNative { return "native" }
    if code_kind == trusted.CodeKindFnGlint { return "glint" }
    if code_kind == trusted.CodeKindFnHeliosO1 { return "helios-o1" }
    if code_kind == trusted.CodeKindFnHeliosO2 { return "helios-o2" }
    return "unknown"
}

/// Runs a collection of `kind` at a runtime safepoint on `env`.
export TriggerGc(env: mut runtime.Env, kind: GcKind): bool {
    if !env.pk.Pairs(&*env.s.agent_cx) || halo.Flagged(&*env.s.agent_cx) {
        return false
    }
    match kind {
        .Nursery {
            env.s.agent_cx.collect_due = 1
            runtime.Safepoint(env)
        }
        .Full {
            runtime.RequestFullCollection(&*env)
            runtime.Safepoint(env)
        }
        .Evacuate {
            saved := env.s.agent_cx.stress
            env.s.agent_cx.stress = saved | halo.StressEvacuateAll
            runtime.RequestFullCollection(&*env)
            runtime.Safepoint(env)
            env.s.agent_cx.stress = saved
        }
    }
    return (env.s.agent_cx.flags & cx.FlagIntegrity) == 0
}

CheckOctTestObject(ctx: uint, idx: u32): u32 {
    c1 := trusted.VerifyCheckCell(ctx, idx, elements.CheckElementsCell)
    if c1 != cx.CheckPassed {
        return c1
    }
    return trusted.VerifyCheckCell(ctx, idx, closure.CheckDynEnv)
}

OctTestShapeChecksum(ctx: uint, shape_id: u32): u64 {
    return shape.ShapeChecksumHook(trusted.VerifyContextShapes(ctx), shape_id)
}

/// Runs HV1-lite heap verification over `env` and returns the number of findings (0 = clean).
export VerifyHeapEnv(env: &runtime.Env, a: &Arena): vm.Error!u32 {
    n := &*env.s.nursery
    v := walk.HeapView(
        c: env.s.c,
        bt: &*env.s.bt,
        shapes: env.ss.Table(),
        types: env.types,
        open_top: n.OpenTop(&*env.s.agent_cx),
        open_block: n.OpenBlock(),
    )
    var sums := try verify.ShapeChecksums.New(4096, 64)
    defer sums.Release()
    vctx := trusted.VerifyContext.New(v.c, v.bt, v.shapes)
    hooks := cx.VerifyHooks(
        ctx: vctx.Ctx(),
        shape_checksum: some(OctTestShapeChecksum),
        check_object: some(CheckOctTestObject),
        check_shape: none,
    )
    rep := try verify.VerifyHeap(a, &v, &hooks, &sums)
    return rep.failures
}

/// Formats object `v`'s shape id as a decimal string in `a`, or `none` if `v` is not an Object.
export ShapeOfValue(env: &runtime.Env, a: &Arena, v: word.Value): OutOfMemory!?str from a {
    if !word.IsObject(v) {
        return none
    }
    obj := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, obj, cage.ObjectHeaderBytes)
    return some(try a.Fmt("{s}", (s: sid)))
}

/// Returns object `v`'s elements kind byte, or `none` if `v` is not an Object.
export ElementsKindByteOfValue(env: &runtime.Env, v: word.Value): ?u8 {
    if !word.IsObject(v) {
        return none
    }
    obj := word.RefIndex(v)
    return some(env.s.bt.CellLoadAux8(env.s.c, obj, cage.ObjectHeaderBytes) & cage.KindMask)
}

/// Returns object `v`'s elements kind name, or `none` if `v` is not an Object.
export ElementsKindOfValue(env: &runtime.Env, v: word.Value): ?str {
    k := ElementsKindByteOfValue(env, v) else {
        return none
    }
    return some(ElementsKindName(k))
}

/// Returns function `v`'s code kind byte, or `none` if `v` is not a function object.
export TierCodeKindOfValue(env: &runtime.Env, v: word.Value): ?u8 {
    if !word.IsObject(v) {
        return none
    }
    obj := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, obj, cage.ObjectHeaderBytes)
    srec := env.ss.GetShape(sid)
    if !cell.IsFunctionType(srec.instance_type) {
        return none
    }
    fn_idx := env.s.bt.CellLoadRef32(env.s.c, obj, closure.OffCaptureCount, closure.OffFunctionIndex)
    entry := env.code.GetFunction(fn_idx) else {
        return none
    }
    return some(entry.Kind())
}

/// Returns function `v`'s current execution tier name, or `none` if `v` is not a function object.
export TierOfValue(env: &runtime.Env, v: word.Value): ?str {
    k := TierCodeKindOfValue(env, v) else {
        return none
    }
    return some(TierName(k))
}

/// Toggles stress mode/hook `name` on (`on == true`) or off (`on == false`) in `env`'s `cx.stress` word.
/// Returns `false` if `name` is not registered in `stress.StressOf`.
export SetStressHook(env: mut runtime.Env, name: str, on: bool): bool {
    bit := stress.StressOf(name) else {
        return false
    }
    if on {
        env.s.agent_cx.stress = env.s.agent_cx.stress | bit
    } else {
        env.s.agent_cx.stress = env.s.agent_cx.stress & ~bit
    }
    return true
}

// Reads a short ASCII/UTF-8 string argument (<= 64 bytes) from a JS String word without heap allocation.
ReadShortStringArg(env: mut runtime.Env, v: word.Value, buf: mut []u8): ?str from buf {
    if !word.IsString(v) {
        return none
    }
    flat := env.s.Flatten(word.RefIndex(v)) else {
        return none
    }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        return none
    }
    n := Cast[int](span.len)
    if n < 0 || n > buf.Len() {
        return none
    }
    cl.ReadBytes(span.idx, span.size, span.off, mut buf[0..n])
    s := str.From(buf[0..n]) else {
        return none
    }
    return some(s)
}

AllocJsString(env: mut runtime.Env, s: str): word.Value {
    idx := env.s.NewFlat(s.AsBytes()) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeString(idx) else {
        runtime.InternalIn(env)
    }
}

/// `octavian.test.gc(kind)` native implementation (`"nursery" | "full" | "evacuate"`, default `"full"`).
export NativeTestGc(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    var kind := GcKind.Full
    if argc > 0 {
        arg := runtime.Arg(&*env, fp, 0)
        if !word.IsUndefined(arg) {
            var buf: [64]u8 = [0; 64]
            name := ReadShortStringArg(env, arg, mut buf) else {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "octavian.test.gc: expected collection kind string")
            }
            kind = ParseGcKind(name) else {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "octavian.test.gc: unknown collection kind")
            }
        }
    }
    if !TriggerGc(env, kind) {
        return runtime.ThrowIn(env, runtime.ErrorKind.Internal, "octavian.test.gc: heap integrity flag set")
    }
    return word.Undefined
}

/// `octavian.test.verifyHeap` native implementation (runs HV1-lite and throws on any finding).
export NativeTestVerifyHeap(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    failures := VerifyHeapEnv(&*env, &sc) else {
        return runtime.InternalIn(env)
    }
    if failures != 0 {
        return runtime.ThrowIn(env, runtime.ErrorKind.Internal, "octavian.test.verifyHeap: heap verification failed")
    }
    return word.Undefined
}

/// `octavian.test.shapeOf(o)` native implementation (returns decimal shape id string or throws TypeError).
export NativeTestShapeOf(env: mut runtime.Env, fp: u64): word.Value {
    arg := runtime.Arg(&*env, fp, 0)
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    s := (ShapeOfValue(&*env, &sc, arg) else {
        return runtime.InternalIn(env)
    }) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "octavian.test.shapeOf: expected an Object")
    }
    return AllocJsString(env, s)
}

/// `octavian.test.elementsKind(a)` native implementation (returns elements kind string or throws TypeError).
export NativeTestElementsKind(env: mut runtime.Env, fp: u64): word.Value {
    arg := runtime.Arg(&*env, fp, 0)
    k := ElementsKindByteOfValue(&*env, arg) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "octavian.test.elementsKind: expected an Object")
    }
    return AllocJsString(env, ElementsKindName(k))
}

/// `octavian.test.tierOf(f)` native implementation (returns tier string or throws TypeError).
export NativeTestTierOf(env: mut runtime.Env, fp: u64): word.Value {
    arg := runtime.Arg(&*env, fp, 0)
    k := TierCodeKindOfValue(&*env, arg) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "octavian.test.tierOf: expected a Function")
    }
    return AllocJsString(env, TierName(k))
}

/// `octavian.test.stress(hook)` native implementation (toggles stress bit in `cx.stress`).
export NativeTestStress(env: mut runtime.Env, fp: u64): word.Value {
    arg0 := runtime.Arg(&*env, fp, 0)
    var buf: [64]u8 = [0; 64]
    name := ReadShortStringArg(env, arg0, mut buf) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "octavian.test.stress: expected hook name string")
    }
    if runtime.Arg(&*env, fp, 1) == word.True {
        if !SetStressHook(env, name, true) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "octavian.test.stress: unknown stress hook name")
        }
        return word.True
    }
    if !SetStressHook(env, name, false) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "octavian.test.stress: unknown stress hook name")
    }
    return word.False
}

/// Native functions exported by `octavian.test` in checking shells (`gc`, `verifyHeap`, `shapeOf`, `elementsKind`, `tierOf`, `stress`).
export const OctTestNatives: [6]runtime.NativeFn = [
    NativeTestGc,
    NativeTestVerifyHeap,
    NativeTestShapeOf,
    NativeTestElementsKind,
    NativeTestTierOf,
    NativeTestStress,
]

/// Property names matching `OctTestNatives` order.
export const OctTestNames: [6]str = [
    "gc",
    "verifyHeap",
    "shapeOf",
    "elementsKind",
    "tierOf",
    "stress",
]

/// Function `.length` arities matching `OctTestNatives` order.
export const OctTestArities: [6]u32 = [1, 0, 1, 1, 1, 2]

AtomIn(env: mut runtime.Env, name: str): vm.Error!u32 {
    return env.s.InternBytes(env.atoms, name.AsBytes()) else {
        fail OutOfMemory
    }
}

DefineDataOn(env: mut runtime.Env, obj: word.Value, name: u32, v: word.Value): vm.Error!void {
    if word.IsSentinel(runtime.GenericDefineNamed(env, obj, name, v)) {
        fail vm.RangeError
    }
}

/// Installs `globalThis.octavian.test` using `natives` entries starting at `offset` (CS38-rooted across allocations).
export InstallOctTestWith(env: mut runtime.Env, natives: runtime.NativeTable, offset: u32): vm.Error!void {
    oct_obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(oct_obj) {
        fail vm.RangeError
    }
    t := runtime.ReserveTopWith(env, &[oct_obj, word.Undefined]) else {
        fail vm.RangeError
    }
    defer runtime.Release(env, t)

    test_obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(test_obj) {
        fail vm.RangeError
    }
    t.Store(mut *env.vs, 1, test_obj)

    for i in 0..OctTestNames.Len() {
        atom := try AtomIn(env, OctTestNames[i])
        fn_obj := try runtime.NewBuiltinFunction(
            env,
            natives.Index(offset +% Trunc[u32](i)),
            atom,
            OctTestArities[i],
            false,
        )
        try DefineDataOn(env, t.Load(&*env.vs, 1), atom, fn_obj)
    }

    test_atom := try AtomIn(env, "test")
    try DefineDataOn(env, t.Load(&*env.vs, 0), test_atom, t.Load(&*env.vs, 1))

    oct_atom := try AtomIn(env, "octavian")
    young := halo.NamesNursery(&*env.s.bt, t.Load(&*env.vs, 0))
    made := try env.realm.DefineGlobalProperty(
        oct_atom,
        t.Load(&*env.vs, 0),
        shape.AttrWritable | shape.AttrConfigurable,
        0,
        0,
    )
    cell_ref := made else {
        fail vm.RangeError
    }
    if young {
        env.trusted_rem.Add(runtime.RangeGlobalDict, cell_ref.slot)
    }
}

/// Registers `fns` (typically `OctTestNatives`) on `env` as `env.natives` and installs `globalThis.octavian.test`
/// (for standalone checking hosts).
export InstallOctTestStandalone(env: mut runtime.Env, fns: []runtime.NativeFn into env): vm.Error!void {
    natives := try runtime.RegisterNatives(mut *env.code, fns)
    env.natives = natives
    try InstallOctTestWith(env, natives, 0)
}

/// Builds `octavian.Options` for a checking run with `stress.DefaultCheckingHooks` plus `extra_stress` and `nursery_blocks`.
export DefaultCheckOptions(extra_stress: u32, nursery_blocks: u32): octavian.Options {
    hooks := stress.DefaultCheckingHooks()
    return octavian.Options(
        simulated: false,
        checks: octavian.ChecksRecord(slot: hooks.checks_slot, stress: hooks.stress_mask | extra_stress),
        coverage: 0,
        nursery_blocks: nursery_blocks,
        cluster_inbox_slots: 0,
    )
}

/// Runs `w.VerifyHeap` and confirms zero findings and `!w.HeapLost`.
export VerifyInsideClean(w: &octavian.Inside): bool {
    if w.HeapLost() {
        return false
    }
    failures := w.VerifyHeap() else {
        return false
    }
    return failures == 0
}
