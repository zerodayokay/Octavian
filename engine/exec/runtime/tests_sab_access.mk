// Why: TypedArray element access over SharedArrayBuffers must support all 12 element
// types, growable AUTO length tracking, and moving GC during valueOf coercion.
// What: unit tests for TypedArray operations backed by fixed and growable SABs.
// How: executes reads, writes, concurrent-grow AUTO sizing, BigInt64/BigUint64 cells,
// and nursery collections triggered inside index/value coercion callbacks.

import oct_heap.cx
import oct_heap.halo
import oct_heap.shared_mem
import oct_heap.stack
import oct_heap.trusted
import oct_heap.walk
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.value
import oct_platform.vm
import stdmath = std.math

type SabBody = fn(env: mut Env, fx: &Fixture, ck: mut string.Checks): void

struct SabRun {
    body: SabBody
    ck: string.Checks
}

/// ValueOf helper 0: grows the SAB stored in `env.s.agent_cx.pending` to 16 bytes, runs moving GC, returns `42`.
SabValueOfGrowGcInt32(env: mut Env, fp: u64): word.Value {
    _ = fp
    bw := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    if word.IsObject(bw) {
        _ = GrowTestSab(env, word.RefIndex(bw), 16)
    }
    env.s.agent_cx.collect_due = 1
    Safepoint(env)
    return word.BoxInt32(42)
}

/// ValueOf helper 1: grows the SAB stored in `env.s.agent_cx.pending` to 16 bytes, runs moving GC, returns `-99n`.
SabValueOfGrowGcBigInt(env: mut Env, fp: u64): word.Value {
    _ = fp
    bw := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    if word.IsObject(bw) {
        _ = GrowTestSab(env, word.RefIndex(bw), 16)
    }
    env.s.agent_cx.collect_due = 1
    Safepoint(env)
    bi := bigint.NewBigInt(mut HeapOf(mut *env.s), true, &[u64(99)]) else {
        return InternalIn(env)
    }
    return word.EncodeBigIntUnchecked(bi)
}

const SabTestNatives: [2]NativeFn = [SabValueOfGrowGcInt32, SabValueOfGrowGcBigInt]

WithSabEnv(sys: &System, body: SabBody): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := SabRun(body: body, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], TestSecret, SabEnvOnHeap, mut run)
    return run.ck.AllHeld()
}

SabEnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut SabRun): string.HeapError!void {
    _ = input
    var ss_store := trusted.ClusterTrustedAlloc.New(henv.pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(henv.pool, &ss_store, 4096, 64, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var talloc := trusted.AgentTrustedAlloc.New(henv.pool, 262_144)
    defer {
        _ = talloc.Release()
    }
    s.agent_cx.agent_id = TestAgent
    state := s.state
    var agent := try shape.AgentShapes.New(&talloc, state, TestAgent)
    defer agent.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, TestAgent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.NewWithStores(a, &ss, none, 1, 0, TestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), TestSecret, s.c, 256)
    defer r1.Release()
    r1.SetSharedMemory(true)
    names := try InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(1024, 1024)
    defer ct.Release()
    if !StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    fns := SabTestNatives
    natives := try RegisterNatives(mut ct, &fns)
    var out := List[u8].New(a)
    var embed_buf := List[u8].New(a)
    var trem := halo.TrustedRemembered.New(a)
    defer trem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try closure.RegisterClosureTypes(mut types)
    try exotic.RegisterExoticTypes(mut types)
    try string.RegisterTypes(mut types)
    try bigint.RegisterTypes(mut types)
    try elements.RegisterStoreTypes(mut types)
    var jobs := JobQueue.New(a)
    var env := Env(
        s: mut *s,
        pk: henv.pk,
        cycle: mut cyc,
        ss: &ss,
        agent: some(&agent),
        atoms: henv.atoms,
        realm: mut r1,
        names: names,
        call: Call,
        vs: mut vs,
        code: mut ct,
        ray: none,
        tier: none,
        first_glint_budget: none,
        natives: natives,
        out: mut out,
        embed_buf: mut embed_buf,
        script: none,
        scratch: a,
        jobs: mut jobs,
        trusted_rem: mut trem,
        types: &types,
        after_collect: none,
        proxy: none,
        clock: none,
        symbol_reg: none,
        hash_gen: none,
        pinned_syms: none,
        random_state: RandomState.Default(),
        global_object: word.Undefined,
        root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks,
        host_event_loop: none,
        module_hooks: none,
    )
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    run.ck.That(try InstallTestIntrinsics(mut env))
    fx := Fixture(a: a, hasher: henv.hasher)
    run.body(mut env, &fx, mut run.ck)
}

MakeTestSab(env: mut Env, byte_len: u64, max_byte_len: u64, growable: bool): ?u32 {
    eff_max := if growable && max_byte_len > byte_len { max_byte_len } else { byte_len }
    flags := trusted.StoreFlagShared | (if growable { trusted.StoreFlagResizable } else { 0 })
    store_idx := env.realm.AllocateSharedStore(env.s.c, env.s.tbl, byte_len, eff_max, flags) else {
        return none
    }
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceSharedArrayBuffer, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 1, env.realm.Subspace(), 0)) else {
        return none
    }
    rec := env.ss.GetShape(sid)
    var h := HeapOf(mut *env.s)
    buf := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots) else {
        return none
    }
    if !h.StoreRaw64(buf.idx, buf.size, OffBufferMeta, u64(store_idx.raw)) {
        return none
    }
    return some(buf.idx)
}

SabStoreOf(env: &Env, sab_idx: u32): trusted.StoreIndex {
    raw := env.s.bt.CellLoadValue(env.s.c, sab_idx, ArrayBufferCellBytes, OffBufferMeta)
    return trusted.StoreIndex(raw: Trunc[u32](raw & 0xFFFF_FFFF))
}

GrowTestSab(env: mut Env, sab_idx: u32, new_len: u64): bool {
    store_idx := SabStoreOf(&*env, sab_idx)
    env.realm.ResizeSharedStore(env.s.c, env.s.tbl, store_idx, new_len) else {
        return false
    }
    return true
}

SabAllKindsBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    buf := MakeTestSab(env, 32, 32, false) else {
        ck.That(false)
        return
    }
    bw := word.EncodeObjectUnchecked(buf)
    t := ReserveTopWith(env, &[bw, word.Undefined, word.Undefined]) else {
        ck.That(false)
        return
    }
    defer Release(env, t)
    k0 := prop.PropertyKey.Index(i: 0)
    k1 := prop.PropertyKey.Index(i: 1)

    // Int8 / Uint8 / Uint8Clamped
    if ta := MakeTestTypedArray(env, cell.InstanceInt8Array, word.RefIndex(t.Load(&*env.vs, 0)), 0, 4, false) {
        w := word.EncodeObjectUnchecked(ta)
        ck.That(SetProperty(env, ta, k0, word.BoxInt32(-5), w) == word.True)
        ck.That(GetProperty(env, ta, k0, w) == word.BoxInt32(-5))
        ck.That(SetProperty(env, ta, k1, word.BoxInt32(255), w) == word.True)
        ck.That(GetProperty(env, ta, k1, w) == word.BoxInt32(-1))
        sv := env.realm.SharedStoreView(SabStoreOf(&*env, word.RefIndex(t.Load(&*env.vs, 0))))
        ck.That(shared_mem.Load8(env.s.c, sv.offset) == 0xFB && shared_mem.Load8(env.s.c, sv.offset +% 1) == 0xFF)
    } else {
        ck.That(false)
    }
    if ta := MakeTestTypedArray(env, cell.InstanceUint8Array, word.RefIndex(t.Load(&*env.vs, 0)), 1, 3, false) {
        w := word.EncodeObjectUnchecked(ta)
        ck.That(SetProperty(env, ta, k0, word.BoxInt32(-1), w) == word.True)
        ck.That(GetProperty(env, ta, k0, w) == word.BoxInt32(255))
    } else {
        ck.That(false)
    }
    if ta := MakeTestTypedArray(env, cell.InstanceUint8ClampedArray, word.RefIndex(t.Load(&*env.vs, 0)), 2, 4, false) {
        w := word.EncodeObjectUnchecked(ta)
        ck.That(SetProperty(env, ta, k0, word.Box(-10.0), w) == word.True && GetProperty(env, ta, k0, w) == word.BoxInt32(0))
        ck.That(SetProperty(env, ta, k0, word.Box(300.0), w) == word.True && GetProperty(env, ta, k0, w) == word.BoxInt32(255))
        ck.That(SetProperty(env, ta, k0, word.Box(2.5), w) == word.True && GetProperty(env, ta, k0, w) == word.BoxInt32(2))
        ck.That(SetProperty(env, ta, k0, word.Box(3.5), w) == word.True && GetProperty(env, ta, k0, w) == word.BoxInt32(4))
        ck.That(SetProperty(env, ta, k0, word.Box(stdmath.Nan), w) == word.True && GetProperty(env, ta, k0, w) == word.BoxInt32(0))
    } else {
        ck.That(false)
    }

    // Int16 / Uint16 / Float16 (with aligned byteOffset = 2)
    if ta := MakeTestTypedArray(env, cell.InstanceInt16Array, word.RefIndex(t.Load(&*env.vs, 0)), 2, 2, false) {
        w := word.EncodeObjectUnchecked(ta)
        ck.That(SetProperty(env, ta, k0, word.BoxInt32(-32768), w) == word.True && GetProperty(env, ta, k0, w) == word.BoxInt32(-32768))
        sv := env.realm.SharedStoreView(SabStoreOf(&*env, word.RefIndex(t.Load(&*env.vs, 0))))
        ck.That(shared_mem.Load16(env.s.c, sv.offset +% 2) == 0x8000)
    } else {
        ck.That(false)
    }
    if ta := MakeTestTypedArray(env, cell.InstanceUint16Array, word.RefIndex(t.Load(&*env.vs, 0)), 2, 2, false) {
        w := word.EncodeObjectUnchecked(ta)
        ck.That(SetProperty(env, ta, k0, word.BoxInt32(-1), w) == word.True && GetProperty(env, ta, k0, w) == word.BoxInt32(65535))
    } else {
        ck.That(false)
    }
    if ta := MakeTestTypedArray(env, cell.InstanceFloat16Array, word.RefIndex(t.Load(&*env.vs, 0)), 2, 2, false) {
        w := word.EncodeObjectUnchecked(ta)
        ck.That(SetProperty(env, ta, k0, word.Box(1.5), w) == word.True && value.NumberValue(GetProperty(env, ta, k0, w)) == 1.5)
        ck.That(SetProperty(env, ta, k1, word.Box(70000.0), w) == word.True && stdmath.IsInf(value.NumberValue(GetProperty(env, ta, k1, w))))
    } else {
        ck.That(false)
    }

    // Int32 / Uint32 / Float32 (with aligned byteOffset = 4)
    if ta := MakeTestTypedArray(env, cell.InstanceInt32Array, word.RefIndex(t.Load(&*env.vs, 0)), 4, 2, false) {
        w := word.EncodeObjectUnchecked(ta)
        ck.That(SetProperty(env, ta, k0, word.Box(-2147483649.0), w) == word.True && GetProperty(env, ta, k0, w) == word.BoxInt32(2147483647))
        // Direct shared_mem store is visible through TypedArrayGetElement.
        sv := env.realm.SharedStoreView(SabStoreOf(&*env, word.RefIndex(t.Load(&*env.vs, 0))))
        shared_mem.Store32(env.s.c, sv.offset +% 8, 0xFFFF_FFFC)
        ck.That(GetProperty(env, ta, k1, w) == word.BoxInt32(-4))
    } else {
        ck.That(false)
    }
    if ta := MakeTestTypedArray(env, cell.InstanceUint32Array, word.RefIndex(t.Load(&*env.vs, 0)), 4, 2, false) {
        w := word.EncodeObjectUnchecked(ta)
        ck.That(SetProperty(env, ta, k0, word.BoxInt32(-1), w) == word.True)
        ck.That(value.NumberValue(GetProperty(env, ta, k0, w)) == 4294967295.0)
    } else {
        ck.That(false)
    }
    if ta := MakeTestTypedArray(env, cell.InstanceFloat32Array, word.RefIndex(t.Load(&*env.vs, 0)), 4, 2, false) {
        w := word.EncodeObjectUnchecked(ta)
        ck.That(SetProperty(env, ta, k0, word.Box(3.25), w) == word.True && value.NumberValue(GetProperty(env, ta, k0, w)) == 3.25)
    } else {
        ck.That(false)
    }

    // Float64 / BigInt64 / BigUint64 (with aligned byteOffset = 8)
    if ta := MakeTestTypedArray(env, cell.InstanceFloat64Array, word.RefIndex(t.Load(&*env.vs, 0)), 8, 2, false) {
        w := word.EncodeObjectUnchecked(ta)
        ck.That(SetProperty(env, ta, k0, word.Box(-123.625), w) == word.True && value.NumberValue(GetProperty(env, ta, k0, w)) == -123.625)
        sv := env.realm.SharedStoreView(SabStoreOf(&*env, word.RefIndex(t.Load(&*env.vs, 0))))
        ck.That(shared_mem.Load64(env.s.c, sv.offset +% 8) == (-123.625).Bits())
    } else {
        ck.That(false)
    }
    if ta := MakeTestTypedArray(env, cell.InstanceBigInt64Array, word.RefIndex(t.Load(&*env.vs, 0)), 8, 2, false) {
        t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(ta))
        bi := bigint.NewBigInt(mut HeapOf(mut *env.s), true, &[u64(9_000_000_000_000_000_000)]) else {
            ck.That(false)
            return
        }
        t.Store(mut *env.vs, 2, word.EncodeBigIntUnchecked(bi))
        ck.That(SetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0, t.Load(&*env.vs, 2), t.Load(&*env.vs, 1)) == word.True)
        got := GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0, t.Load(&*env.vs, 1))
        ck.That(word.IsBigInt(got))
        if word.IsBigInt(got) {
            var h_bi := HeapOf(mut *env.s)
            cl := bigint.CellsOf(&h_bi)
            ck.That(cl.IsNegative(word.RefIndex(got)) && cl.LimbCount(word.RefIndex(got)) == 1 && cl.Limb(word.RefIndex(got), 1, 0) == 9_000_000_000_000_000_000)
        }
        ck.That(ThrewTypeError(env, SetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k1, word.BoxInt32(5), t.Load(&*env.vs, 1))))
        s12345 := Str(env, "12345") else {
            ck.That(false)
            return
        }
        ck.That(SetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k1, s12345, t.Load(&*env.vs, 1)) == word.True)
        got1 := GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k1, t.Load(&*env.vs, 1))
        ck.That(word.IsBigInt(got1) && bigint.CellsOf(&HeapOf(mut *env.s)).Limb(word.RefIndex(got1), 1, 0) == 12345)
    } else {
        ck.That(false)
    }
    if ta := MakeTestTypedArray(env, cell.InstanceBigUint64Array, word.RefIndex(t.Load(&*env.vs, 0)), 8, 2, false) {
        t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(ta))
        bi := bigint.NewBigInt(mut HeapOf(mut *env.s), true, &[u64(1)]) else {
            ck.That(false)
            return
        }
        t.Store(mut *env.vs, 2, word.EncodeBigIntUnchecked(bi))
        ck.That(SetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0, t.Load(&*env.vs, 2), t.Load(&*env.vs, 1)) == word.True)
        got := GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0, t.Load(&*env.vs, 1))
        ck.That(word.IsBigInt(got))
        if word.IsBigInt(got) {
            var h_bi := HeapOf(mut *env.s)
            cl := bigint.CellsOf(&h_bi)
            ck.That(!cl.IsNegative(word.RefIndex(got)) && cl.Limb(word.RefIndex(got), 1, 0) == 0xFFFF_FFFF_FFFF_FFFF)
        }
    } else {
        ck.That(false)
    }
}

test "L6-04 Ray TypedArray element access handles all 12 kinds over SharedArrayBuffer" (sys: &System) {
    Assert(WithSabEnv(sys, SabAllKindsBody).Must())
}

SabGrowableAutoBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    buf := MakeTestSab(env, 8, 32, true) else {
        ck.That(false)
        return
    }
    bw := word.EncodeObjectUnchecked(buf)
    // AUTO Int32Array at byteOffset = 4 (initially 1 element) and fixed Int32Array at byteOffset = 0 (2 elements).
    ta_auto := MakeTestTypedArray(env, cell.InstanceInt32Array, word.RefIndex(bw), 4, 0, true) else {
        ck.That(false)
        return
    }
    ta_fixed := MakeTestTypedArray(env, cell.InstanceInt32Array, word.RefIndex(bw), 0, 2, false) else {
        ck.That(false)
        return
    }
    t := ReserveTopWith(env, &[bw, word.EncodeObjectUnchecked(ta_auto), word.EncodeObjectUnchecked(ta_fixed)]) else {
        ck.That(false)
        return
    }
    defer Release(env, t)

    // Ensure OOB and invalid canonical keys never fall through to Object.prototype.
    op := env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    ck.That(GenericDefineKeyed(env, op, word.BoxInt32(3), word.BoxInt32(999)) != word.Exc)

    k0 := prop.PropertyKey.Index(i: 0)
    k1 := prop.PropertyKey.Index(i: 1)
    k2 := prop.PropertyKey.Index(i: 2)
    k3 := prop.PropertyKey.Index(i: 3)
    k4 := prop.PropertyKey.Index(i: 4)
    k_neg0 := TestPropKey(env, "-0") else {
        ck.That(false)
        return
    }
    k_neg1 := TestPropKey(env, "-1") else {
        ck.That(false)
        return
    }

    var auto_idx := word.RefIndex(t.Load(&*env.vs, 1))
    var auto_w := t.Load(&*env.vs, 1)
    ck.That(ObjectHasProperty(env, auto_idx, k0) == word.True)
    ck.That(ObjectHasProperty(env, auto_idx, k1) == word.False)
    ck.That(ObjectHasProperty(env, auto_idx, k3) == word.False)
    ck.That(ObjectHasProperty(env, auto_idx, k_neg0) == word.False)
    ck.That(ObjectHasProperty(env, auto_idx, k_neg1) == word.False)
    ck.That(GetProperty(env, auto_idx, k3, auto_w) == word.Undefined)
    ck.That(DeleteProperty(env, auto_idx, k0) == word.False && DeleteProperty(env, auto_idx, k3) == word.True)
    d_oob := DataDescriptor(word.BoxInt32(1), shape.AttrDefaultData)
    ck.That(DefineOwnProperty(env, auto_idx, k3, &d_oob) == word.False)

    var idxs := List[u32].New(fx.a)
    var names := List[word.Value].New(fx.a)
    ck.That(OwnPropertyKeysStatus(env, auto_idx, mut idxs, mut names) == word.Undefined)
    ck.That(idxs.Len() == 1 && idxs.Items()[0] == 0)

    // Grow growable SAB from 8 bytes to 20 bytes -> AUTO view now covers 4 elements (0..3); fixed stays length 2.
    ck.That(GrowTestSab(env, word.RefIndex(t.Load(&*env.vs, 0)), 20))
    auto_idx = word.RefIndex(t.Load(&*env.vs, 1))
    auto_w = t.Load(&*env.vs, 1)
    fixed_idx := word.RefIndex(t.Load(&*env.vs, 2))
    fixed_w := t.Load(&*env.vs, 2)

    ck.That(ObjectHasProperty(env, auto_idx, k3) == word.True)
    ck.That(GetProperty(env, auto_idx, k3, auto_w) == word.BoxInt32(0))
    ck.That(GetProperty(env, auto_idx, k4, auto_w) == word.Undefined)
    ck.That(SetProperty(env, auto_idx, k3, word.BoxInt32(123), auto_w) == word.True)
    ck.That(GetProperty(env, auto_idx, k3, auto_w) == word.BoxInt32(123))

    ck.That(ObjectHasProperty(env, fixed_idx, k2) == word.False)
    ck.That(GetProperty(env, fixed_idx, k2, fixed_w) == word.Undefined)

    idxs.Clear()
    names.Clear()
    ck.That(OwnPropertyKeysStatus(env, auto_idx, mut idxs, mut names) == word.Undefined)
    ck.That(idxs.Len() == 4 && idxs.Items()[0] == 0 && idxs.Items()[3] == 3)

    // Zero-length SharedArrayBuffer: AUTO view has length 0 and no valid integer indexes.
    zbuf := MakeTestSab(env, 0, 16, true) else {
        ck.That(false)
        return
    }
    zta := MakeTestTypedArray(env, cell.InstanceUint8Array, zbuf, 0, 0, true) else {
        ck.That(false)
        return
    }
    zt := ReserveTopWith(env, &[word.EncodeObjectUnchecked(zta)]) else {
        ck.That(false)
        return
    }
    defer Release(env, zt)
    zta_idx := word.RefIndex(zt.Load(&*env.vs, 0))
    ck.That(ObjectHasProperty(env, zta_idx, k0) == word.False)
    ck.That(GetProperty(env, zta_idx, k0, zt.Load(&*env.vs, 0)) == word.Undefined)
    idxs.Clear()
    names.Clear()
    ck.That(OwnPropertyKeysStatus(env, zta_idx, mut idxs, mut names) == word.Undefined)
    ck.That(idxs.Len() == 0)
}

test "L6-04 Ray TypedArray tracks growable SharedArrayBuffer AUTO length and OOB isolation" (sys: &System) {
    Assert(WithSabEnv(sys, SabGrowableAutoBody).Must())
}

SabRaceGcValueOfBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    // 1. AUTO Int32Array over growable SAB (4 -> 16 bytes): ta[2] is initially OOB, valueOf() grows SAB + triggers moving GC.
    buf1 := MakeTestSab(env, 4, 16, true) else {
        ck.That(false)
        return
    }
    bw1 := word.EncodeObjectUnchecked(buf1)
    ta_auto := MakeTestTypedArray(env, cell.InstanceInt32Array, word.RefIndex(bw1), 0, 0, true) else {
        ck.That(false)
        return
    }
    obj_vo1 := NewObj(env) else {
        ck.That(false)
        return
    }
    t := ReserveTopWith(env, &[bw1, word.EncodeObjectUnchecked(ta_auto), word.EncodeObjectUnchecked(obj_vo1)]) else {
        ck.That(false)
        return
    }
    defer Release(env, t)
    vo_atom := Atom(env, "valueOf") else {
        ck.That(false)
        return
    }
    ck.That(GenericDefineNamed(env, t.Load(&*env.vs, 2), vo_atom, Builtin(env, 0, false)) != word.Exc)
    k2 := prop.PropertyKey.Index(i: 2)
    ck.That(GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k2, t.Load(&*env.vs, 1)) == word.Undefined)
    env.s.agent_cx.pending = t.Load(&*env.vs, 0)
    gc_before := CollectionCount(&*env)
    ck.That(SetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k2, t.Load(&*env.vs, 2), t.Load(&*env.vs, 1)) == word.True)
    ck.That(CollectionCount(&*env) > gc_before)
    ck.That(GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k2, t.Load(&*env.vs, 1)) == word.BoxInt32(42))

    // 2. Fixed-length Int32Array (len = 1) over growable SAB (4 -> 16 bytes): valueOf() grows SAB, but index 2 stays OOB!
    buf2 := MakeTestSab(env, 4, 16, true) else {
        ck.That(false)
        return
    }
    bw2 := word.EncodeObjectUnchecked(buf2)
    ta_fixed := MakeTestTypedArray(env, cell.InstanceInt32Array, word.RefIndex(bw2), 0, 1, false) else {
        ck.That(false)
        return
    }
    obj_vo2 := NewObj(env) else {
        ck.That(false)
        return
    }
    t2 := ReserveTopWith(env, &[bw2, word.EncodeObjectUnchecked(ta_fixed), word.EncodeObjectUnchecked(obj_vo2)]) else {
        ck.That(false)
        return
    }
    defer Release(env, t2)
    ck.That(GenericDefineNamed(env, t2.Load(&*env.vs, 2), vo_atom, Builtin(env, 0, false)) != word.Exc)
    env.s.agent_cx.pending = t2.Load(&*env.vs, 0)
    ck.That(SetProperty(env, word.RefIndex(t2.Load(&*env.vs, 1)), k2, t2.Load(&*env.vs, 2), t2.Load(&*env.vs, 1)) == word.True)
    ck.That(GetProperty(env, word.RefIndex(t2.Load(&*env.vs, 1)), k2, t2.Load(&*env.vs, 1)) == word.Undefined)
    sv2 := env.realm.SharedStoreView(SabStoreOf(&*env, word.RefIndex(t2.Load(&*env.vs, 0))))
    ck.That(sv2.byte_len == 16 && shared_mem.Load32(env.s.c, sv2.offset +% 8) == 0)

    // 3. AUTO BigInt64Array over growable SAB (8 -> 16 bytes): valueOf() grows SAB + runs moving GC + returns -99n,
    //    then read allocates BigInt cell cleanly and passes Halo HV1 walk.
    buf3 := MakeTestSab(env, 8, 16, true) else {
        ck.That(false)
        return
    }
    bw3 := word.EncodeObjectUnchecked(buf3)
    ta_bi := MakeTestTypedArray(env, cell.InstanceBigInt64Array, word.RefIndex(bw3), 0, 0, true) else {
        ck.That(false)
        return
    }
    obj_vo3 := NewObj(env) else {
        ck.That(false)
        return
    }
    t3 := ReserveTopWith(env, &[bw3, word.EncodeObjectUnchecked(ta_bi), word.EncodeObjectUnchecked(obj_vo3), word.Undefined]) else {
        ck.That(false)
        return
    }
    defer Release(env, t3)
    ck.That(GenericDefineNamed(env, t3.Load(&*env.vs, 2), vo_atom, Builtin(env, 1, false)) != word.Exc)
    k1 := prop.PropertyKey.Index(i: 1)
    env.s.agent_cx.pending = t3.Load(&*env.vs, 0)
    gc_bi_before := CollectionCount(&*env)
    ck.That(SetProperty(env, word.RefIndex(t3.Load(&*env.vs, 1)), k1, t3.Load(&*env.vs, 2), t3.Load(&*env.vs, 1)) == word.True)
    ck.That(CollectionCount(&*env) > gc_bi_before)

    got := GetProperty(env, word.RefIndex(t3.Load(&*env.vs, 1)), k1, t3.Load(&*env.vs, 1))
    t3.Store(mut *env.vs, 3, got)
    // Trigger another moving GC after BigInt64Array read allocation and verify HV1 heap integrity.
    env.s.agent_cx.collect_due = 1
    Safepoint(env)
    v := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
    hooks := cx.NoVerifyHooks
    hr := walk.Walk(fx.a, &v, &hooks) else {
        ck.That(false)
        return
    }
    ck.That(hr.Ok())
    got_after := t3.Load(&*env.vs, 3)
    ck.That(word.IsBigInt(got_after))
    if word.IsBigInt(got_after) {
        var h_bi := HeapOf(mut *env.s)
        cl := bigint.CellsOf(&h_bi)
        ck.That(cl.IsNegative(word.RefIndex(got_after)) && cl.LimbCount(word.RefIndex(got_after)) == 1 && cl.Limb(word.RefIndex(got_after), 1, 0) == 99)
    }
}

test "L6-04 Ray TypedArray valueOf() growable SAB + moving GC (CS38) + BigInt64 HV1" (sys: &System) {
    Assert(WithSabEnv(sys, SabRaceGcValueOfBody).Must())
}

SabCorruptionAndDefineBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    // 1. Corrupted OffTaArrayLength (0x8000_0000_0000_0000 and 100 > raw_byte_len >> shift) clamps per TA3 (no G1 panic).
    t := ReserveTop(env, 4) else {
        ck.That(false)
        return
    }
    defer Release(env, t)

    buf := MakeTestSab(env, 16, 16, false) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 0, word.EncodeObjectUnchecked(buf))
    ta_fixed := MakeTestTypedArray(env, cell.InstanceInt32Array, word.RefIndex(t.Load(&*env.vs, 0)), 0, 2, false) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(ta_fixed))
    non_buf := NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 2, word.EncodeObjectUnchecked(non_buf))
    ta_mis := MakeTestTypedArray(env, cell.InstanceInt32Array, word.RefIndex(t.Load(&*env.vs, 0)), 1, 1, false) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 3, word.EncodeObjectUnchecked(ta_mis))

    k0 := prop.PropertyKey.Index(i: 0)
    k2 := prop.PropertyKey.Index(i: 2)
    var idxs := List[u32].New(fx.a)
    var names := List[word.Value].New(fx.a)

    ck.That(env.s.bt.CellStoreValue(env.s.c, word.RefIndex(t.Load(&*env.vs, 1)), TypedArrayCellBytes, OffTaArrayLength, 0x8000_0000_0000_0000))
    ck.That(ObjectHasProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k2) == word.False)
    ck.That(GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k2, t.Load(&*env.vs, 1)) == word.Undefined)
    ck.That(OwnPropertyKeysStatus(env, word.RefIndex(t.Load(&*env.vs, 1)), mut idxs, mut names) == word.Undefined)
    ck.That(idxs.Len() == 2 && idxs.Items()[0] == 0 && idxs.Items()[1] == 1)

    ck.That(env.s.bt.CellStoreValue(env.s.c, word.RefIndex(t.Load(&*env.vs, 1)), TypedArrayCellBytes, OffTaArrayLength, 100))
    ck.That(ObjectHasProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k2) == word.False)
    idxs.Clear()
    names.Clear()
    ck.That(OwnPropertyKeysStatus(env, word.RefIndex(t.Load(&*env.vs, 1)), mut idxs, mut names) == word.Undefined)
    ck.That(idxs.Len() == 2)

    // 2. Misaligned OffTaByteOffset (1) on SAB Int32Array fails closed (undefined on get, InternalError on set, no Assert panic).
    ck.That(GetProperty(env, word.RefIndex(t.Load(&*env.vs, 3)), k0, t.Load(&*env.vs, 3)) == word.Undefined)
    ck.That(SetProperty(env, word.RefIndex(t.Load(&*env.vs, 3)), k0, word.BoxInt32(7), t.Load(&*env.vs, 3)) == word.Exc)
    env.s.agent_cx.pending = word.Undefined

    // 3. Corrupted OffTaBuffer pointing to non-buffer cell is treated as detached (never decodes word 2 as OffBufferMeta).
    var h := HeapOf(mut *env.s)
    ck.That(h.StoreValue(word.RefIndex(t.Load(&*env.vs, 1)), TypedArrayCellBytes, OffTaBuffer, t.Load(&*env.vs, 2)))
    ck.That(ObjectHasProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0) == word.False)
    ck.That(GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k0, t.Load(&*env.vs, 1)) == word.Undefined)
    idxs.Clear()
    names.Clear()
    ck.That(OwnPropertyKeysStatus(env, word.RefIndex(t.Load(&*env.vs, 1)), mut idxs, mut names) == word.Undefined)
    ck.That(idxs.Len() == 0)

    // 4. DefineOwnProperty over growable SAB AUTO view with valueOf() grow + moving GC.
    gt := ReserveTop(env, 4) else {
        ck.That(false)
        return
    }
    defer Release(env, gt)
    gbuf := MakeTestSab(env, 4, 16, true) else {
        ck.That(false)
        return
    }
    gt.Store(mut *env.vs, 0, word.EncodeObjectUnchecked(gbuf))
    gta := MakeTestTypedArray(env, cell.InstanceInt32Array, word.RefIndex(gt.Load(&*env.vs, 0)), 0, 0, true) else {
        ck.That(false)
        return
    }
    gt.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(gta))
    vo_obj := NewObj(env) else {
        ck.That(false)
        return
    }
    gt.Store(mut *env.vs, 2, word.EncodeObjectUnchecked(vo_obj))
    vo_fn := Builtin(env, 0, false)
    gt.Store(mut *env.vs, 3, vo_fn)
    vo_atom := Atom(env, "valueOf") else {
        ck.That(false)
        return
    }
    ck.That(GenericDefineNamed(env, gt.Load(&*env.vs, 2), vo_atom, gt.Load(&*env.vs, 3)) != word.Exc)
    env.s.agent_cx.pending = gt.Load(&*env.vs, 0)
    d_ok := DataDescriptor(gt.Load(&*env.vs, 2), shape.AttrDefaultData)
    ck.That(DefineOwnProperty(env, word.RefIndex(gt.Load(&*env.vs, 1)), k0, &d_ok) == word.True)
    ck.That(GetProperty(env, word.RefIndex(gt.Load(&*env.vs, 1)), k0, gt.Load(&*env.vs, 1)) == word.BoxInt32(42))
    ck.That(GetProperty(env, word.RefIndex(gt.Load(&*env.vs, 1)), k2, gt.Load(&*env.vs, 1)) == word.BoxInt32(0))
}

test "L6-04 Ray TypedArray SAB TA3/G1 clamp, non-buffer/unaligned guards, and DefineOwnProperty" (sys: &System) {
    Assert(WithSabEnv(sys, SabCorruptionAndDefineBody).Must())
}
