// Why: sync generators, async functions, and async generators suspend and resume frame
// registers, promises, and execution state across yields and awaits.
// What: internal runtime execution helpers for Generator, AsyncFunction, and AsyncGenerator.
// How: backs suspended state on cell.InstanceGenerator with a GC-traced CaptureList of
// live registers, pc, promise capability, and queued async requests.

import oct_front.lumen
import oct_heap.cx
import oct_heap.roots
import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape

// Generators, Async Functions, and Async Generators runtime execution (ECMA-262 27.5, 27.6, 27.7; O06 Step 6).
// Uses `cell.InstanceGenerator` (3 fixed words: `+16` raw magic/kind/state/flags, `+24` FieldKindValue `undefined`,
// `+32` FieldKindRef32Lo `state_cl` CaptureList cage index + `+36` raw `0`) so all live frame registers & promises
// stay 100% GC-traced and HV1 V7-clean under moving nursery and evacuating GC.

/// Distinct high-32 magic for real Generator / AsyncFunction / AsyncGenerator cells (vs ShadowRealm & InternalReg).
const MagicGeneratorHigh: u64 = 0x4F43_474E_0000_0000
const MagicGeneratorMask: u64 = 0xFFFF_FFFF_0000_0000

const GenKindSync: u32 = 0
const GenKindAsyncFn: u32 = 1
const GenKindAsyncGen: u32 = 2

const GenStateSuspendedStart: u32 = 0
const GenStateSuspendedYield: u32 = 1
const GenStateExecuting: u32 = 2
const GenStateCompleted: u32 = 3
const GenStateAwaitingReturn: u32 = 4

const GenFlagInitialReturned: u32 = 1

const OffGenHeader: u64 = 16
const OffGenUnusedVal: u64 = 24
const OffGenStateRef: u64 = 32
const OffGenStateHiPad: u64 = 36
const GenCellBytes: u64 = 40

// Flat 5-element stride per queued request inside `AsyncGenerator`'s internal JS Array (zero internal cells in `Place.Element`).
const AsyncReqStride: u32 = 5
const AsyncReqOffMode: u32 = 0
const AsyncReqOffVal: u32 = 1
const AsyncReqOffPromise: u32 = 2
const AsyncReqOffResolve: u32 = 3
const AsyncReqOffReject: u32 = 4

// Fixed 16-slot state CaptureList indices.
const GenStateLen: u32 = 16
const GenSlotCallee: u32 = 0
const GenSlotNewTarget: u32 = 1
const GenSlotThis: u32 = 2
const GenSlotPromise: u32 = 3
const GenSlotResolve: u32 = 4
const GenSlotReject: u32 = 5
const GenSlotResumeMode: u32 = 6
const GenSlotResumeVal: u32 = 7
const GenSlotFnIndex: u32 = 8
const GenSlotResumePc: u32 = 9
const GenSlotSuspendPc: u32 = 10
const GenSlotDestReg: u32 = 11
const GenSlotGenReg: u32 = 12
const GenSlotActiveFp: u32 = 13
const GenSlotSavedRegs: u32 = 14
const GenSlotAsyncQueue: u32 = 15

PackGenHeader(kind: u32, state: u32, flags: u32): u64 {
    return MagicGeneratorHigh | (u64(kind & 0xF) << 24) | (u64(state & 0xFF) << 16) | u64(flags & 0xFFFF)
}

IsGeneratorObj(env: &Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    if LookShape(env, idx).instance_type != cell.InstanceGenerator {
        return false
    }
    hdr := env.s.bt.CellLoadValue(env.s.c, idx, GenCellBytes, OffGenHeader)
    return (hdr & MagicGeneratorMask) == MagicGeneratorHigh
}

GenHeaderOf(env: &Env, gen_idx: u32): u64 {
    return env.s.bt.CellLoadValue(env.s.c, gen_idx, GenCellBytes, OffGenHeader)
}

GenKindOfHeader(hdr: u64): u32 {
    return Trunc[u32]((hdr >> 24) & 0xF)
}

GenStateOfHeader(hdr: u64): u32 {
    return Trunc[u32]((hdr >> 16) & 0xFF)
}

GenFlagsOfHeader(hdr: u64): u32 {
    return Trunc[u32](hdr & 0xFFFF)
}

SetGenHeader(env: mut Env, t: &Temps, gen_slot: u64, kind: u32, state: u32, flags: u32): bool {
    var h := HeapOf(mut *env.s)
    return h.StoreRaw64(word.RefIndex(t.Load(&*env.vs, gen_slot)), GenCellBytes, OffGenHeader, PackGenHeader(kind, state, flags))
}

GenStateListIdx(env: &Env, gen_idx: u32): ?u32 {
    st := env.s.bt.CellLoadRef32(env.s.c, gen_idx, GenCellBytes, OffGenStateRef)
    if st == 0 {
        return none
    }
    return some(st)
}

GenSlotGet(env: &Env, gen_idx: u32, slot: u32): word.Value {
    st := GenStateListIdx(env, gen_idx) else {
        return word.Undefined
    }
    return CaptureListAtIn(env, st, GenStateLen, slot)
}

// Writes a non-GC raw/immediate word (`Undefined`, boxed i32/f64) into `t[gen_slot]`'s state CaptureList.
GenSlotSetRaw(env: mut Env, t: &Temps, gen_slot: u64, slot: u32, raw_w: u64): bool {
    var h := HeapOf(mut *env.s)
    st := h.LoadU32(word.RefIndex(t.Load(&*env.vs, gen_slot)), GenCellBytes, OffGenStateRef)
    if st == 0 {
        return false
    }
    return h.StoreValue(st, closure.CaptureListBytes(GenStateLen), closure.OffCaptureListWords +% (u64(slot) << 3), raw_w)
}

// Writes rooted `t[val_slot]` into `t[gen_slot]`'s state CaptureList (100% moving-GC safe).
GenSlotSetFrom(env: mut Env, t: &Temps, gen_slot: u64, slot: u32, val_slot: u64): bool {
    var h := HeapOf(mut *env.s)
    st := h.LoadU32(word.RefIndex(t.Load(&*env.vs, gen_slot)), GenCellBytes, OffGenStateRef)
    if st == 0 {
        return false
    }
    return h.StoreValue(st, closure.CaptureListBytes(GenStateLen), closure.OffCaptureListWords +% (u64(slot) << 3), t.Load(&*env.vs, val_slot))
}

// Releases a `Temps` reservation and immediately pops generator frame `fp` with zero allocations/collections.
ReleaseAndPopGenFrame(acx: mut cx.Cx, vs: mut stack.VmStack, t: Temps, fp: u64) {
    if t.pushed {
        if acx.lumen_fp == t.fp {
            _ = PopFrame(acx, &*vs, t.fp)
        }
    } else {
        cur := vs.ReadFrameCell(t.fp, stack.CellArgc)
        if t.prev < cur {
            vs.WriteFrameCell(t.fp, stack.CellArgc, t.prev)
            acx.vm_sp = t.fp +% (stack.CellArgsBase +% t.prev) *% stack.VmStackCellBytes
        }
    }
    _ = PopFrame(acx, &*vs, fp)
}

BoxU64Num(n: u64): word.Value {
    if n <= 0x7FFF_FFFF {
        return word.BoxInt32(Trunc[i32](n))
    }
    return word.Box(Cast[f64](n))
}

UnboxU64Num(v: word.Value): u64 {
    if word.IsInt32(v) {
        i := word.UnboxInt32(v)
        return if i >= 0 { u64(Cast[u32](i)) } else { 0 }
    }
    if word.IsDouble(v) {
        f := word.UnboxDouble(v)
        return if f >= 0.0 { Cast[u64](f) } else { 0 }
    }
    return 0
}

// Allocates a fresh `InstanceGenerator` cell with a 16-slot `state_cl` CaptureList and optional prototype `proto_w`.
AllocGeneratorObj(env: mut Env, kind: u32, proto_w: word.Value): word.Value {
    t := ReserveTopWith(env, &[proto_w, word.Undefined, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    var init_state: [16]word.Value = [word.Undefined; 16]
    var h1 := HeapOf(mut *env.s)
    st_idx := closure.NewCaptureList(mut h1, &init_state) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(st_idx))

    key := shape.MakeRootShapeKey(cell.InstanceGenerator, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 3, env.realm.Subspace(), 0)
    sid := env.ss.GetOrCreateRootShape(none, key) else err {
        return Fault(env, err)
    }
    rec := env.ss.GetShape(sid)
    var h2 := HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h2, sid, &rec, elements.KindPackedAny, &closure.NoSlots) else err {
        return Fault(env, err)
    }
    if !h2.StoreRaw64(o.idx, o.size, OffGenHeader, PackGenHeader(kind, GenStateExecuting, 0)) ||
        !h2.InitValue(o.idx, o.size, OffGenUnusedVal, word.Undefined) ||
        !h2.StoreRaw32(o.idx, o.size, OffGenStateHiPad, 0) ||
        !h2.InitRef32(o.idx, o.size, OffGenStateRef, word.RefIndex(t.Load(&*env.vs, 1))) {
        return InternalIn(env)
    }
    t.Store(mut *env.vs, 2, word.EncodeObjectUnchecked(o.idx))
    pv := t.Load(&*env.vs, 0)
    if word.IsObject(pv) {
        sp := SetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, 2)), pv)
        if word.IsSentinel(sp) {
            return sp
        }
    }
    return t.Load(&*env.vs, 2)
}

// Finds the exact active `InstanceGenerator` owning frame `fp` (unique via `active_fp == fp && gen_reg == r`,
// falling back to `"__tla_<fp>"` in `InternalRegistry` for top-level-await ES modules without `GenStart`).
FindFrameGenerator(env: mut Env, fp: u64): ?word.Value {
    fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
    e := env.code.GetFunction(fn_idx) else {
        return none
    }
    total := u32(e.Arity()) +% u32(e.Regs())
    var r: u32 = 1
    for r <= total {
        v := env.vs.ReadReg(fp, r)
        if IsGeneratorObj(&*env, v) {
            g_idx := word.RefIndex(v)
            hdr := GenHeaderOf(&*env, g_idx)
            if GenStateOfHeader(hdr) == GenStateExecuting {
                greg := GenSlotGet(&*env, g_idx, GenSlotGenReg)
                afp := GenSlotGet(&*env, g_idx, GenSlotActiveFp)
                if word.IsInt32(greg) && u32(Cast[u32](word.UnboxInt32(greg))) == r && !word.IsUndefined(afp) && UnboxU64Num(afp) == fp {
                    return some(v)
                }
            }
        }
        r = r +% 1
    }
    var sc := env.scratch.Sub() else {
        return none
    }
    defer sc.Free()
    key := RealmCacheKey(&sc, "__tla_", Trunc[u32](fp)) else {
        return none
    }
    tla := InternalRegGetBytes(env, key)
    if IsGeneratorObj(&*env, tla) {
        return some(tla)
    }
    return none
}

// Saves all registers & overflow args of frame `fp` into `t[gen_slot]`'s state CaptureList cleanly under moving GC.
// Allocates `saved_cl` FIRST (while `fp` is still live & rooted on VM stack), then copies frame cells without allocating!
SaveFrameIntoGen(env: mut Env, fp: u64, t: &Temps, gen_slot: u64, resume_pc: u32, suspend_pc: u32, dest_reg: u32): word.Value {
    fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
    e := env.code.GetFunction(fn_idx) else {
        return InternalIn(env)
    }
    argc := Trunc[u32](env.vs.ReadFrameCell(fp, stack.CellArgc))
    arity := u32(e.Arity())
    regs := u32(e.Regs())
    max_args := if argc > arity { argc } else { arity }
    cell_count := regs +% max_args
    saved_len := cell_count +% 3

    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    undefs := sc.Slice[word.Value](Cast[int](saved_len)) else {
        return Fault(env, OutOfMemory)
    }
    for i in 0..Cast[int](saved_len) {
        undefs[i] = word.Undefined
    }
    // Allocate CaptureList filled with Undefined FIRST so any GC moves both `fp` cells and `t[gen_slot]` together!
    var h1 := HeapOf(mut *env.s)
    saved_idx := closure.NewCaptureList(mut h1, undefs[..]) else err {
        return Fault(env, err)
    }
    // Zero allocations from here to return: copy live post-GC words straight from `fp` into `saved_idx`.
    saved_bytes := closure.CaptureListBytes(saved_len)
    if !h1.StoreValue(saved_idx, saved_bytes, closure.OffCaptureListWords, word.BoxInt32(Trunc[i32](argc))) ||
        !h1.StoreValue(saved_idx, saved_bytes, closure.OffCaptureListWords +% 8, word.BoxInt32(Trunc[i32](arity))) ||
        !h1.StoreValue(saved_idx, saved_bytes, closure.OffCaptureListWords +% 16, word.BoxInt32(Trunc[i32](regs))) {
        return InternalIn(env)
    }
    var i: u32 = 0
    for i < cell_count {
        v := env.vs.ReadFrameCell(fp, stack.CellArgsBase +% u64(i))
        off := closure.OffCaptureListWords +% (u64(i +% 3) << 3)
        if !h1.StoreValue(saved_idx, saved_bytes, off, v) {
            return InternalIn(env)
        }
        i = i +% 1
    }
    // Store saved_idx immediately via `h1` (zero allocations since `NewCaptureList`), then set remaining state slots via rooted `t[gen_slot]`.
    st_bytes := closure.CaptureListBytes(GenStateLen)
    if !h1.StoreValue(h1.LoadU32(word.RefIndex(t.Load(&*env.vs, gen_slot)), GenCellBytes, OffGenStateRef), st_bytes, closure.OffCaptureListWords +% (u64(GenSlotSavedRegs) << 3), word.EncodeObjectUnchecked(saved_idx)) {
        return InternalIn(env)
    }
    _ = GenSlotSetRaw(env, t, gen_slot, GenSlotThis, env.vs.ReadReg(fp, 0))
    _ = GenSlotSetRaw(env, t, gen_slot, GenSlotFnIndex, BoxU64Num(u64(fn_idx)))
    _ = GenSlotSetRaw(env, t, gen_slot, GenSlotResumePc, BoxU64Num(u64(resume_pc)))
    _ = GenSlotSetRaw(env, t, gen_slot, GenSlotSuspendPc, BoxU64Num(u64(suspend_pc)))
    _ = GenSlotSetRaw(env, t, gen_slot, GenSlotDestReg, word.BoxInt32(Trunc[i32](dest_reg)))
    _ = GenSlotSetRaw(env, t, gen_slot, GenSlotActiveFp, word.Undefined)
    return word.Undefined
}

// Pushes a fresh Lumen frame for suspended generator `t[gen_slot]` and restores every saved cell (100% moving-GC-safe).
PushAndRestoreGenFrame(env: mut Env, t: &Temps, gen_slot: u64): ?u64 {
    g_idx := word.RefIndex(t.Load(&*env.vs, gen_slot))
    saved_w := GenSlotGet(&*env, g_idx, GenSlotSavedRegs)
    if !word.IsObject(saved_w) {
        _ = InternalIn(env)
        return none
    }
    saved_idx := word.RefIndex(saved_w)
    saved_len := CaptureListLenIn(&*env, saved_idx)
    if saved_len < 3 {
        _ = InternalIn(env)
        return none
    }
    argc_w := CaptureListAtIn(&*env, saved_idx, saved_len, 0)
    argc := Cast[u32](word.UnboxInt32(argc_w))
    arity_w := CaptureListAtIn(&*env, saved_idx, saved_len, 1)
    arity := Trunc[u16](Cast[u32](word.UnboxInt32(arity_w)))
    regs_w := CaptureListAtIn(&*env, saved_idx, saved_len, 2)
    regs := Trunc[u16](Cast[u32](word.UnboxInt32(regs_w)))
    fn_w := GenSlotGet(&*env, g_idx, GenSlotFnIndex)
    fn_idx := Trunc[u32](UnboxU64Num(fn_w))
    callee := GenSlotGet(&*env, g_idx, GenSlotCallee)
    nt := GenSlotGet(&*env, g_idx, GenSlotNewTarget)
    this_v := GenSlotGet(&*env, g_idx, GenSlotThis)

    fp := env.s.agent_cx.vm_sp
    f := CallFrame(
        fn_index: fn_idx,
        arity: arity,
        regs: regs,
        argc: argc,
        return_state: 0,
        callee: callee,
        new_target: nt,
        this: this_v,
        realm: Trunc[uint](env.realm.RecordAddr()),
    )
    var rh := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        _ = InternalIn(env)
        return none
    }
    if word.IsSentinel(PushFrame(mut rh, mut *env.vs, &f)) {
        _ = ThrowIn(env, ErrorKind.RangeError, "Maximum call stack size exceeded")
        return none
    }
    Prologue(mut *env.vs, fp, arity, regs, argc)
    // Reload post-PushFrame `g_idx` and `saved_idx` (no allocations below).
    g_now := word.RefIndex(t.Load(&*env.vs, gen_slot))
    s_now := word.RefIndex(GenSlotGet(&*env, g_now, GenSlotSavedRegs))
    s_len := CaptureListLenIn(&*env, s_now)
    var i: u32 = 3
    for i < s_len {
        env.vs.WriteFrameCell(fp, stack.CellArgsBase +% u64(i -% 3), CaptureListAtIn(&*env, s_now, s_len, i))
        i = i +% 1
    }
    _ = GenSlotSetRaw(env, t, gen_slot, GenSlotActiveFp, BoxU64Num(fp))
    greg := GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, gen_slot)), GenSlotGenReg)
    if word.IsInt32(greg) && word.UnboxInt32(greg) < 0 {
        SetTlaEntry(env, fp, t.Load(&*env.vs, gen_slot))
    }
    return some(fp)
}

SetTlaEntry(env: mut Env, fp: u64, val: word.Value) {
    var sc := env.scratch.Sub() else {
        return
    }
    defer sc.Free()
    key := RealmCacheKey(&sc, "__tla_", Trunc[u32](fp)) else {
        return
    }
    _ = InternalRegSetBytes(env, key, val)
}

// `Op.GenStart d`: allocates the generator / async function / async generator state object and writes it to `d`.
GenStartAt(env: mut Env, fp: u64, x: &Exited): Resume {
    dest_reg := Reg(x, 0)
    callee := env.vs.ReadFrameCell(fp, stack.CellCallee)
    nt := env.vs.ReadFrameCell(fp, stack.CellNewTarget)
    fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
    var fkind := lumen.FunctionKind.Normal
    if img := FrameImage(&*env.code, &*env.vs, fp) {
        if info := lumen.ImageFunction(img.Bytes()) {
            fkind = info.kind
        }
    }
    kind: u32 = match fkind {
        .Generator { GenKindSync }
        .AsyncGenerator { GenKindAsyncGen }
        _ { GenKindAsyncFn }
    }
    // Temps: 0=callee, 1=nt, 2=proto_or_cap_p, 3=cap_res, 4=cap_rej, 5=gen_obj.
    t := ReserveTopWith(env, &[callee, nt, word.Undefined, word.Undefined, word.Undefined, word.Undefined]) else {
        return Resume(fp: fp, pc: x.ins.pc, raise: word.Exc)
    }
    defer Release(env, t)

    if kind == GenKindSync || kind == GenKindAsyncGen {
        // OrdinaryCreateFromConstructor(callee, %GeneratorPrototype% / %AsyncGeneratorPrototype%).
        is_ag := kind == GenKindAsyncGen
        var proto := word.Undefined
        if word.IsObject(t.Load(&*env.vs, 0)) {
            p := GenericGetNamed(env, t.Load(&*env.vs, 0), env.names.prototype)
            if word.IsSentinel(p) {
                return Resume(fp: fp, pc: x.ins.pc, raise: p)
            }
            if word.IsObject(p) {
                proto = p
            }
        }
        if !word.IsObject(proto) {
            def_p := GetGenInstanceProto(env, is_ag)
            if word.IsSentinel(def_p) {
                return Resume(fp: fp, pc: x.ins.pc, raise: def_p)
            }
            proto = def_p
        }
        t.Store(mut *env.vs, 2, proto)
        g := AllocGeneratorObj(env, kind, t.Load(&*env.vs, 2))
        if word.IsSentinel(g) {
            return Resume(fp: fp, pc: x.ins.pc, raise: g)
        }
        t.Store(mut *env.vs, 5, g)
        if is_ag {
            // Allocate empty async request queue `[NewArray, 0]`.
            qarr := NewArrayIn(env)
            if word.IsSentinel(qarr) {
                return Resume(fp: fp, pc: x.ins.pc, raise: qarr)
            }
            t.Store(mut *env.vs, 3, qarr)
            var hq := HeapOf(mut *env.s)
            var qpair: [2]word.Value = [t.Load(&*env.vs, 3), word.BoxInt32(0)]
            qcl := closure.NewCaptureList(mut hq, &qpair) else err {
                return Resume(fp: fp, pc: x.ins.pc, raise: Fault(env, err))
            }
            t.Store(mut *env.vs, 3, word.EncodeObjectUnchecked(qcl))
            _ = GenSlotSetFrom(env, &t, 5, GenSlotAsyncQueue, 3)
        }
    } else {
        // AsyncFunction: allocate internal InstanceGenerator + NewPromiseCapability(%Promise%).
        t.Store(mut *env.vs, 2, PromiseConstructorOf(&*env))
        made := NewPromiseCapability(env, &t, 2, false)
        if word.IsSentinel(made) {
            return Resume(fp: fp, pc: x.ins.pc, raise: made)
        }
        g := AllocGeneratorObj(env, GenKindAsyncFn, word.Undefined)
        if word.IsSentinel(g) {
            return Resume(fp: fp, pc: x.ins.pc, raise: g)
        }
        t.Store(mut *env.vs, 5, g)
        _ = GenSlotSetFrom(env, &t, 5, GenSlotPromise, 2)
        _ = GenSlotSetFrom(env, &t, 5, GenSlotResolve, 3)
        _ = GenSlotSetFrom(env, &t, 5, GenSlotReject, 4)
    }

    _ = GenSlotSetFrom(env, &t, 5, GenSlotCallee, 0)
    _ = GenSlotSetFrom(env, &t, 5, GenSlotNewTarget, 1)
    _ = GenSlotSetRaw(env, &t, 5, GenSlotFnIndex, BoxU64Num(u64(fn_idx)))
    _ = GenSlotSetRaw(env, &t, 5, GenSlotGenReg, word.BoxInt32(Trunc[i32](dest_reg)))
    _ = GenSlotSetRaw(env, &t, 5, GenSlotActiveFp, BoxU64Num(fp))
    env.vs.WriteReg(fp, dest_reg, t.Load(&*env.vs, 5))
    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
}

// `Op.Yield d, s, i`: suspends a sync or async generator, pops its frame, and delivers the result.
YieldAt(env: mut Env, fp: u64, x: &Exited): Resume {
    dest_reg := Reg(x, 0)
    gen_w := FindFrameGenerator(env, fp) else {
        return Resume(fp: fp, pc: x.ins.pc, raise: InternalIn(env))
    }
    init_y := [gen_w, In(&*env, fp, x, 1)]
    t := ReserveTopWith(env, &init_y) else {
        return Resume(fp: fp, pc: x.ins.pc, raise: word.Exc)
    }

    sv := SaveFrameIntoGen(env, fp, &t, 0, x.next, x.ins.pc, dest_reg)
    if word.IsSentinel(sv) {
        is_term := sv == word.Term
        Release(env, t)
        return Resume(fp: fp, pc: x.ins.pc, raise: if is_term { word.Term } else { word.Exc })
    }
    hdr := GenHeaderOf(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
    kind := GenKindOfHeader(hdr)
    flags := GenFlagsOfHeader(hdr)
    was_initial := (flags & GenFlagInitialReturned) == 0
    next_state := if was_initial { GenStateSuspendedStart } else { GenStateSuspendedYield }
    _ = SetGenHeader(env, &t, 0, kind, next_state, flags | GenFlagInitialReturned)

    // Pop temps and active generator frame with zero allocations, then re-root on caller's stack!
    gen_saved := t.Load(&*env.vs, 0)
    val_saved := t.Load(&*env.vs, 1)
    ReleaseAndPopGenFrame(mut *env.s.agent_cx, mut *env.vs, t, fp)

    if was_initial {
        return Resume(fp: SuspendReturnFp, pc: 0, raise: gen_saved)
    }
    // Re-root across post-pop allocations (`CreateIterResultObject` / `AsyncGenResolveNext`).
    init_y2 := [gen_saved, val_saved]
    t2 := ReserveTopWith(env, &init_y2) else {
        return Resume(fp: SuspendReturnFp, pc: 0, raise: word.Exc)
    }
    defer Release(env, t2)
    if kind == GenKindSync {
        ir := CreateIterResultObject(env, t2.Load(&*env.vs, 1), false)
        return Resume(fp: SuspendReturnFp, pc: 0, raise: ir)
    }
    // AsyncGenerator yield: resolve head queued request with `{ value, done: false }` and pump next queued request.
    res := AsyncGenResolveHead(env, &t2, 0, 1, false)
    if word.IsSentinel(res) {
        return Resume(fp: SuspendReturnFp, pc: 0, raise: res)
    }
    pump := AsyncGenResumeNext(env, t2.Load(&*env.vs, 0))
    if word.IsSentinel(pump) {
        return Resume(fp: SuspendReturnFp, pc: 0, raise: pump)
    }
    return Resume(fp: SuspendReturnFp, pc: 0, raise: word.Undefined)
}

// `Op.GenResumeMode mode, val`: writes `(resume_mode, resume_val)` from active generator into `(op0, op1)`.
GenResumeModeAt(env: mut Env, fp: u64, x: &Exited): Resume {
    gen_w := FindFrameGenerator(env, fp) else {
        return Resume(fp: fp, pc: x.ins.pc, raise: InternalIn(env))
    }
    g_idx := word.RefIndex(gen_w)
    mode := GenSlotGet(&*env, g_idx, GenSlotResumeMode)
    rval := GenSlotGet(&*env, g_idx, GenSlotResumeVal)
    env.vs.WriteReg(fp, Reg(x, 0), if word.IsInt32(mode) { mode } else { word.BoxInt32(0) })
    env.vs.WriteReg(fp, Reg(x, 1), rval)
    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
}

// `Op.Await d, s, i`: suspends an async function, async generator, or top-level-await module on `PromiseResolve(s)`.
AwaitAt(env: mut Env, fp: u64, x: &Exited): Resume {
    dest_reg := Reg(x, 0)
    var gen_w := word.Undefined
    if found := FindFrameGenerator(env, fp) {
        gen_w = found
    } else {
        // Lazily allocate an AsyncFn state object for top-level `await` in an ES Module frame.
        // Temps: 0=awaited, 1=cap_p, 2=cap_r, 3=cap_j, 4=g, 5=scratch.
        init_ti := [In(&*env, fp, x, 1), PromiseConstructorOf(&*env), word.Undefined, word.Undefined, word.Undefined, word.Undefined]
        t_init := ReserveTopWith(env, &init_ti) else {
            return Resume(fp: fp, pc: x.ins.pc, raise: word.Exc)
        }
        defer Release(env, t_init)
        made := NewPromiseCapability(env, &t_init, 1, false)
        if word.IsSentinel(made) {
            return Resume(fp: fp, pc: x.ins.pc, raise: made)
        }
        g := AllocGeneratorObj(env, GenKindAsyncFn, word.Undefined)
        if word.IsSentinel(g) {
            return Resume(fp: fp, pc: x.ins.pc, raise: g)
        }
        t_init.Store(mut *env.vs, 4, g)
        t_init.Store(mut *env.vs, 5, env.vs.ReadFrameCell(fp, stack.CellCallee))
        _ = GenSlotSetFrom(env, &t_init, 4, GenSlotCallee, 5)
        t_init.Store(mut *env.vs, 5, env.vs.ReadFrameCell(fp, stack.CellNewTarget))
        _ = GenSlotSetFrom(env, &t_init, 4, GenSlotNewTarget, 5)
        _ = GenSlotSetFrom(env, &t_init, 4, GenSlotPromise, 1)
        _ = GenSlotSetFrom(env, &t_init, 4, GenSlotResolve, 2)
        _ = GenSlotSetFrom(env, &t_init, 4, GenSlotReject, 3)
        _ = GenSlotSetRaw(env, &t_init, 4, GenSlotGenReg, word.BoxInt32(-1))
        _ = GenSlotSetRaw(env, &t_init, 4, GenSlotActiveFp, BoxU64Num(fp))
        gen_w = t_init.Load(&*env.vs, 4)
    }

    init_aw := [gen_w, In(&*env, fp, x, 1)]
    t := ReserveTopWith(env, &init_aw) else {
        return Resume(fp: fp, pc: x.ins.pc, raise: word.Exc)
    }
    sv := SaveFrameIntoGen(env, fp, &t, 0, x.next, x.ins.pc, dest_reg)
    if word.IsSentinel(sv) {
        is_term := sv == word.Term
        Release(env, t)
        return Resume(fp: fp, pc: x.ins.pc, raise: if is_term { word.Term } else { word.Exc })
    }
    hdr := GenHeaderOf(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
    kind := GenKindOfHeader(hdr)
    flags := GenFlagsOfHeader(hdr)
    was_initial := (flags & GenFlagInitialReturned) == 0
    // Keep AsyncGen in `Executing` while awaiting so concurrent `.next()` calls queue cleanly; AsyncFn suspends.
    next_state := if kind == GenKindAsyncGen { GenStateExecuting } else { GenStateSuspendedYield }
    _ = SetGenHeader(env, &t, 0, kind, next_state, flags | GenFlagInitialReturned)

    // Clear any top-level-await fp registry entry before popping `fp`.
    gr_w := GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, 0)), GenSlotGenReg)
    if word.IsInt32(gr_w) && word.UnboxInt32(gr_w) < 0 {
        SetTlaEntry(env, fp, word.Undefined)
    }
    gen_saved := t.Load(&*env.vs, 0)
    val_saved := t.Load(&*env.vs, 1)
    ReleaseAndPopGenFrame(mut *env.s.agent_cx, mut *env.vs, t, fp)

    // Re-root on caller's stack across PromiseResolve + PerformPromiseThen.
    // Temps: 0=gen, 1=p_ctor/promise, 2=cap_r, 3=cap_j, 4=awaited_val, 5=on_fulfill, 6=on_reject, 7=u0, 8=u1, 9=u2.
    init_t2 := [gen_saved, PromiseConstructorOf(&*env), word.Undefined, word.Undefined, val_saved, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined]
    t2 := ReserveTopWith(env, &init_t2) else {
        return Resume(fp: SuspendReturnFp, pc: 0, raise: word.Exc)
    }
    defer Release(env, t2)

    p := PromiseResolve(env, &t2, 1)
    if word.IsSentinel(p) {
        if p == word.Term {
            return Resume(fp: SuspendReturnFp, pc: 0, raise: word.Term)
        }
        // Reject the async function's capability or async generator's head request with the thrown reason.
        MaterializePendingError(env)
        err_v := env.s.agent_cx.pending
        env.s.agent_cx.pending = word.Undefined
        t2.Store(mut *env.vs, 4, err_v)
        _ = FinishAsyncAbrupt(env, &t2, 0, 4)
        ret := if was_initial && kind == GenKindAsyncFn { GenSlotGet(&*env, word.RefIndex(t2.Load(&*env.vs, 0)), GenSlotPromise) } else { word.Undefined }
        return Resume(fp: SuspendReturnFp, pc: 0, raise: ret)
    }
    t2.Store(mut *env.vs, 1, p)
    on_f := NewPromiseFunction(env, KindAsyncResumeFulfill, 1, 2, &t2, 0)
    if word.IsSentinel(on_f) {
        return Resume(fp: SuspendReturnFp, pc: 0, raise: on_f)
    }
    t2.Store(mut *env.vs, 2, on_f)
    on_r := NewPromiseFunction(env, KindAsyncResumeReject, 1, 2, &t2, 0)
    if word.IsSentinel(on_r) {
        return Resume(fp: SuspendReturnFp, pc: 0, raise: on_r)
    }
    t2.Store(mut *env.vs, 3, on_r)
    then_r := PerformPromiseThen(env, &t2, 1, 7)
    if word.IsSentinel(then_r) {
        return Resume(fp: SuspendReturnFp, pc: 0, raise: then_r)
    }
    if was_initial && kind == GenKindAsyncFn {
        return Resume(fp: SuspendReturnFp, pc: 0, raise: GenSlotGet(&*env, word.RefIndex(t2.Load(&*env.vs, 0)), GenSlotPromise))
    }
    return Resume(fp: SuspendReturnFp, pc: 0, raise: word.Undefined)
}

// `Op.AsyncReturn s` / `Op.AsyncThrow s`: completes an async function or async generator.
AsyncReturnAt(env: mut Env, fp: u64, x: &Exited): Resume {
    return AsyncFinishAt(env, fp, x, false)
}

AsyncThrowAt(env: mut Env, fp: u64, x: &Exited): Resume {
    return AsyncFinishAt(env, fp, x, true)
}

AsyncFinishAt(env: mut Env, fp: u64, x: &Exited, is_throw: bool): Resume {
    gen_w := FindFrameGenerator(env, fp) else {
        return Resume(fp: fp, pc: x.ins.pc, raise: InternalIn(env))
    }
    init_af0 := [gen_w, In(&*env, fp, x, 0)]
    t0 := ReserveTopWith(env, &init_af0) else {
        return Resume(fp: fp, pc: x.ins.pc, raise: word.Exc)
    }
    hdr := GenHeaderOf(&*env, word.RefIndex(t0.Load(&*env.vs, 0)))
    kind := GenKindOfHeader(hdr)
    flags := GenFlagsOfHeader(hdr)
    was_initial := (flags & GenFlagInitialReturned) == 0
    _ = SetGenHeader(env, &t0, 0, kind, GenStateCompleted, flags | GenFlagInitialReturned)
    _ = GenSlotSetRaw(env, &t0, 0, GenSlotSavedRegs, word.Undefined)
    _ = GenSlotSetRaw(env, &t0, 0, GenSlotActiveFp, word.Undefined)
    gen_saved := t0.Load(&*env.vs, 0)
    val_saved := t0.Load(&*env.vs, 1)
    ReleaseAndPopGenFrame(mut *env.s.agent_cx, mut *env.vs, t0, fp)

    init_af := [gen_saved, val_saved]
    t := ReserveTopWith(env, &init_af) else {
        return Resume(fp: SuspendReturnFp, pc: 0, raise: word.Exc)
    }
    defer Release(env, t)
    r := if is_throw { FinishAsyncAbrupt(env, &t, 0, 1) } else { FinishAsyncNormal(env, &t, 0, 1) }
    if word.IsSentinel(r) {
        return Resume(fp: SuspendReturnFp, pc: 0, raise: r)
    }
    if was_initial && kind == GenKindAsyncFn {
        return Resume(fp: SuspendReturnFp, pc: 0, raise: GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, 0)), GenSlotPromise))
    }
    return Resume(fp: SuspendReturnFp, pc: 0, raise: word.Undefined)
}

FinishAsyncNormal(env: mut Env, t: &Temps, gen_slot: u64, val_slot: u64): word.Value {
    g_idx := word.RefIndex(t.Load(&*env.vs, gen_slot))
    kind := GenKindOfHeader(GenHeaderOf(&*env, g_idx))
    if kind == GenKindAsyncFn {
        p := GenSlotGet(&*env, g_idx, GenSlotPromise)
        res_fn := GenSlotGet(&*env, g_idx, GenSlotResolve)
        return SettleCapability(env, p, res_fn, false, t.Load(&*env.vs, val_slot))
    }
    r := AsyncGenResolveHead(env, t, gen_slot, val_slot, true)
    if word.IsSentinel(r) {
        return r
    }
    return AsyncGenResumeNext(env, t.Load(&*env.vs, gen_slot))
}

FinishAsyncAbrupt(env: mut Env, t: &Temps, gen_slot: u64, err_slot: u64): word.Value {
    g_idx := word.RefIndex(t.Load(&*env.vs, gen_slot))
    kind := GenKindOfHeader(GenHeaderOf(&*env, g_idx))
    if kind == GenKindAsyncFn {
        p := GenSlotGet(&*env, g_idx, GenSlotPromise)
        rej_fn := GenSlotGet(&*env, g_idx, GenSlotReject)
        return SettleCapability(env, p, rej_fn, true, t.Load(&*env.vs, err_slot))
    }
    r := AsyncGenRejectHead(env, t, gen_slot, err_slot)
    if word.IsSentinel(r) {
        return r
    }
    return AsyncGenResumeNext(env, t.Load(&*env.vs, gen_slot))
}

// Microtask reaction continuation for `Await` fulfillment (`is_reject=false`) or rejection (`is_reject=true`).
AsyncResumeNative(env: mut Env, fp: u64, is_reject: bool): word.Value {
    gen_w := PromiseSlot(env, fp, 1)
    arg := Arg(&*env, fp, 0)
    if !IsGeneratorObj(&*env, gen_w) {
        return word.Undefined
    }
    init_ar := [gen_w, arg]
    t := ReserveTopWith(env, &init_ar) else {
        return word.Exc
    }
    defer Release(env, t)
    hdr := GenHeaderOf(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
    kind := GenKindOfHeader(hdr)
    flags := GenFlagsOfHeader(hdr)
    _ = SetGenHeader(env, &t, 0, kind, GenStateExecuting, flags)

    callee := GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, 0)), GenSlotCallee)
    prev_realm := SwitchEnvToCalleeRealm(env, callee)
    defer RestoreEnvFromCalleeRealm(env, prev_realm)

    ray := env.ray else {
        return InternalIn(env)
    }
    frame_fp := PushAndRestoreGenFrame(env, &t, 0) else {
        return word.Exc
    }
    g_now := word.RefIndex(t.Load(&*env.vs, 0))
    rpc_w := GenSlotGet(&*env, g_now, GenSlotResumePc)
    resume_pc := Trunc[u32](UnboxU64Num(rpc_w))
    spc_w := GenSlotGet(&*env, g_now, GenSlotSuspendPc)
    suspend_pc := Trunc[u32](UnboxU64Num(spc_w))
    dr_w := GenSlotGet(&*env, g_now, GenSlotDestReg)
    dest_reg := Cast[u32](word.UnboxInt32(dr_w))

    var res := word.Undefined
    if is_reject {
        env.s.agent_cx.pending = t.Load(&*env.vs, 1)
        res = ray.RunInWithRaise(env, frame_fp, suspend_pc, word.Exc)
    } else {
        env.vs.WriteReg(frame_fp, dest_reg, t.Load(&*env.vs, 1))
        res = ray.RunIn(env, frame_fp, resume_pc)
    }
    if res == word.Term {
        return word.Term
    }
    // If a top-level-await module returned normally (`Return`), resolve its promise; if uncaught throw, reject it.
    st_after := GenStateOfHeader(GenHeaderOf(&*env, word.RefIndex(t.Load(&*env.vs, 0))))
    if st_after == GenStateExecuting {
        if res == word.Exc {
            MaterializePendingError(env)
            err_v := env.s.agent_cx.pending
            env.s.agent_cx.pending = word.Undefined
            t.Store(mut *env.vs, 1, err_v)
            _ = SetGenHeader(env, &t, 0, kind, GenStateCompleted, flags)
            _ = GenSlotSetRaw(env, &t, 0, GenSlotSavedRegs, word.Undefined)
            _ = GenSlotSetRaw(env, &t, 0, GenSlotActiveFp, word.Undefined)
            _ = FinishAsyncAbrupt(env, &t, 0, 1)
        } else if kind == GenKindAsyncFn {
            t.Store(mut *env.vs, 1, res)
            _ = SetGenHeader(env, &t, 0, kind, GenStateCompleted, flags)
            _ = GenSlotSetRaw(env, &t, 0, GenSlotSavedRegs, word.Undefined)
            _ = GenSlotSetRaw(env, &t, 0, GenSlotActiveFp, word.Undefined)
            _ = FinishAsyncNormal(env, &t, 0, 1)
        }
    }
    return word.Undefined
}

// ECMA-262 27.5.1.2-4 %GeneratorPrototype%.{next, throw, return} (`mode`: 0=Next, 1=Throw, 2=Return).
GenProtoMethodNative(env: mut Env, fp: u64, mode: i32): word.Value {
    this_v := env.vs.ReadReg(fp, 0)
    arg := Arg(&*env, fp, 0)
    if !IsGeneratorObj(&*env, this_v) || GenKindOfHeader(GenHeaderOf(&*env, word.RefIndex(this_v))) != GenKindSync {
        return ThrowIn(env, ErrorKind.TypeError, "Method Generator.prototype method called on incompatible receiver")
    }
    init_gp := [this_v, arg]
    t := ReserveTopWith(env, &init_gp) else {
        return word.Exc
    }
    defer Release(env, t)
    hdr := GenHeaderOf(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
    state := GenStateOfHeader(hdr)
    flags := GenFlagsOfHeader(hdr)
    if state == GenStateExecuting {
        return ThrowIn(env, ErrorKind.TypeError, "Generator is already executing")
    }
    if state == GenStateCompleted {
        if mode == lumen.ResumeThrow {
            env.s.agent_cx.pending = t.Load(&*env.vs, 1)
            return word.Exc
        }
        v := if mode == lumen.ResumeReturn { t.Load(&*env.vs, 1) } else { word.Undefined }
        return CreateIterResultObject(env, v, true)
    }
    // ECMA-262 27.5.3.4 GeneratorResumeAbrupt step 6: `.return` / `.throw` on SuspendedStart completes immediately!
    if state == GenStateSuspendedStart && mode != lumen.ResumeNext {
        _ = SetGenHeader(env, &t, 0, GenKindSync, GenStateCompleted, flags)
        _ = GenSlotSetRaw(env, &t, 0, GenSlotSavedRegs, word.Undefined)
        if mode == lumen.ResumeThrow {
            env.s.agent_cx.pending = t.Load(&*env.vs, 1)
            return word.Exc
        }
        return CreateIterResultObject(env, t.Load(&*env.vs, 1), true)
    }

    _ = GenSlotSetRaw(env, &t, 0, GenSlotResumeMode, word.BoxInt32(mode))
    _ = GenSlotSetFrom(env, &t, 0, GenSlotResumeVal, 1)
    _ = SetGenHeader(env, &t, 0, GenKindSync, GenStateExecuting, flags)

    callee := GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, 0)), GenSlotCallee)
    prev_realm := SwitchEnvToCalleeRealm(env, callee)
    defer RestoreEnvFromCalleeRealm(env, prev_realm)

    ray := env.ray else {
        return InternalIn(env)
    }
    frame_fp := PushAndRestoreGenFrame(env, &t, 0) else {
        return word.Exc
    }
    rpc_w := GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, 0)), GenSlotResumePc)
    resume_pc := Trunc[u32](UnboxU64Num(rpc_w))
    res := ray.RunIn(env, frame_fp, resume_pc)
    t.Store(mut *env.vs, 1, res)

    st_after := GenStateOfHeader(GenHeaderOf(&*env, word.RefIndex(t.Load(&*env.vs, 0))))
    if word.IsSentinel(t.Load(&*env.vs, 1)) {
        _ = SetGenHeader(env, &t, 0, GenKindSync, GenStateCompleted, flags)
        _ = GenSlotSetRaw(env, &t, 0, GenSlotSavedRegs, word.Undefined)
        _ = GenSlotSetRaw(env, &t, 0, GenSlotActiveFp, word.Undefined)
        return t.Load(&*env.vs, 1)
    }
    // If YieldAt suspended, `st_after` is already `GenStateSuspendedYield` and `res` is `{ value, done: false }`.
    if st_after == GenStateExecuting {
        _ = SetGenHeader(env, &t, 0, GenKindSync, GenStateCompleted, flags)
        _ = GenSlotSetRaw(env, &t, 0, GenSlotSavedRegs, word.Undefined)
        _ = GenSlotSetRaw(env, &t, 0, GenSlotActiveFp, word.Undefined)
        return CreateIterResultObject(env, t.Load(&*env.vs, 1), true)
    }
    return t.Load(&*env.vs, 1)
}

// --- AsyncGenerator Request Queue & Resume Pump (ECMA-262 27.6.3) ---

const AsyncGenMaxQueueSlots: u32 = 5_000_000

AsyncGenRollbackQueue(env: mut Env, rt_t: &Temps) {
    var h := HeapOf(mut *env.s)
    arr_idx := word.RefIndex(rt_t.Load(&*env.vs, 0))
    base_len := Trunc[u32](UnboxU64Num(rt_t.Load(&*env.vs, 1)))
    _ = exotic.ArraySetLength(mut h, arr_idx, base_len, none, true, 0) else {}
}

AsyncGenAppendSlot(env: mut Env, rt_t: &Temps, src_t: &Temps, src_slot: u64): word.Value {
    var h := HeapOf(mut *env.s)
    arr_idx := word.RefIndex(rt_t.Load(&*env.vs, 0))
    _ = exotic.ArraySetIndex(mut h, arr_idx, elements.ArrayLength(&h, arr_idx), src_t.Load(&*env.vs, src_slot), true) else err {
        AsyncGenRollbackQueue(env, rt_t)
        return Fault(env, err)
    }
    return word.Undefined
}

AsyncGenAppendI32(env: mut Env, rt_t: &Temps, n: i32): word.Value {
    var h := HeapOf(mut *env.s)
    arr_idx := word.RefIndex(rt_t.Load(&*env.vs, 0))
    _ = exotic.ArraySetIndex(mut h, arr_idx, elements.ArrayLength(&h, arr_idx), word.BoxInt32(n), true) else err {
        AsyncGenRollbackQueue(env, rt_t)
        return Fault(env, err)
    }
    return word.Undefined
}

// Appends a 5-element request `[mode_i32, val, promise, resolve, reject]` flat onto `gen`'s queue array
// (zero internal `CaptureList` cells inside JS Array `Place.Element`, HV1 V7-clean).
// Rolls back `qarr.length` to `base_len` on any write failure so `qarr.length % 5 == 0` is strictly preserved (B-5).
AsyncGenEnqueue(env: mut Env, t: &Temps, gen_slot: u64, mode: i32, val_slot: u64, cap_base: u64): word.Value {
    qcl_w := GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, gen_slot)), GenSlotAsyncQueue)
    if !word.IsObject(qcl_w) {
        return InternalIn(env)
    }
    qarr_w := CaptureListAtIn(&*env, word.RefIndex(qcl_w), 2, 0)
    if !word.IsObject(qarr_w) {
        return InternalIn(env)
    }
    // Temps: 0=qarr, 1=boxed base_len for rollback.
    init_rt := [qarr_w, word.Undefined]
    rt_t := ReserveTopWith(env, &init_rt) else {
        return word.Exc
    }
    defer Release(env, rt_t)
    var h_init := HeapOf(mut *env.s)
    base_len := elements.ArrayLength(&h_init, word.RefIndex(rt_t.Load(&*env.vs, 0)))
    if base_len > AsyncGenMaxQueueSlots -% AsyncReqStride {
        return Fault(env, OutOfMemory)
    }
    rt_t.Store(mut *env.vs, 1, BoxU64Num(u64(base_len)))
    r0 := AsyncGenAppendI32(env, &rt_t, mode)
    if word.IsSentinel(r0) { return r0 }
    r1 := AsyncGenAppendSlot(env, &rt_t, t, val_slot)
    if word.IsSentinel(r1) { return r1 }
    r2 := AsyncGenAppendSlot(env, &rt_t, t, cap_base)
    if word.IsSentinel(r2) { return r2 }
    r3 := AsyncGenAppendSlot(env, &rt_t, t, cap_base +% 1)
    if word.IsSentinel(r3) { return r3 }
    return AsyncGenAppendSlot(env, &rt_t, t, cap_base +% 2)
}

// Advances queue head by `AsyncReqStride`, or resets `head = 0` and truncates `qarr` to length `0` when drained (B-5).
AsyncGenAdvanceOrCompactHead(env: mut Env, pt: &Temps) {
    var h := HeapOf(mut *env.s)
    qlen := elements.ArrayLength(&h, word.RefIndex(pt.Load(&*env.vs, 1)))
    cur_head := Cast[u32](word.UnboxInt32(pt.Load(&*env.vs, 2)))
    next_head := cur_head +% AsyncReqStride
    if next_head < qlen {
        _ = h.StoreValue(word.RefIndex(pt.Load(&*env.vs, 0)), closure.CaptureListBytes(2), closure.OffCaptureListWords +% 8, word.BoxInt32(Cast[i32](next_head)))
        return
    }
    _ = h.StoreValue(word.RefIndex(pt.Load(&*env.vs, 0)), closure.CaptureListBytes(2), closure.OffCaptureListWords +% 8, word.BoxInt32(0))
    _ = exotic.ArraySetLength(mut h, word.RefIndex(pt.Load(&*env.vs, 1)), 0, none, true, 0) else {}
}

// Peeks head 5-slot request into `dst[dst_base..dst_base+5]` (returns false if empty); if `pop` is true, clears slots and advances/compacts queue.
AsyncGenPeekOrPopInto(env: mut Env, gen_idx: u32, pop: bool, dst: &Temps, dst_base: u64): bool {
    qcl_w := GenSlotGet(&*env, gen_idx, GenSlotAsyncQueue)
    if !word.IsObject(qcl_w) {
        return false
    }
    qcl_idx := word.RefIndex(qcl_w)
    qarr_w := CaptureListAtIn(&*env, qcl_idx, 2, 0)
    hi_w := CaptureListAtIn(&*env, qcl_idx, 2, 1)
    head_i := word.UnboxInt32(hi_w)
    if !word.IsObject(qarr_w) || head_i < 0 {
        return false
    }
    // Temps: 0=qcl, 1=qarr, 2=boxed head_i (kept rooted so CS38 sees zero raw ints across mut Env/Heap calls).
    init_pk := [qcl_w, qarr_w, hi_w]
    pt := ReserveTopWith(env, &init_pk) else {
        return false
    }
    defer Release(env, pt)
    if Cast[u32](word.UnboxInt32(pt.Load(&*env.vs, 2))) +% AsyncReqStride > ArrayLenIn(env, word.RefIndex(pt.Load(&*env.vs, 1))) {
        return false
    }
    var k: u32 = 0
    for k < AsyncReqStride {
        idx := Cast[u32](word.UnboxInt32(pt.Load(&*env.vs, 2))) +% k
        v := ReadArrayElemIn(env, word.RefIndex(pt.Load(&*env.vs, 1)), idx)
        dst.Store(mut *env.vs, dst_base +% u64(k), v)
        k = k +% 1
    }
    if pop {
        var j: u32 = 0
        for j < AsyncReqStride {
            var h := HeapOf(mut *env.s)
            idx := Cast[u32](word.UnboxInt32(pt.Load(&*env.vs, 2))) +% j
            _ = exotic.ArraySetIndex(mut h, word.RefIndex(pt.Load(&*env.vs, 1)), idx, word.Undefined, false) else {
                false
            }
            j = j +% 1
        }
        AsyncGenAdvanceOrCompactHead(env, &pt)
    }
    return true
}

AsyncGenResolveHead(env: mut Env, t: &Temps, gen_slot: u64, val_slot: u64, done: bool): word.Value {
    // Temps: 0..4 = popped request [mode, val, promise, resolve, reject], 5 = iter_result.
    rt_t := ReserveTop(env, 6) else {
        return word.Exc
    }
    defer Release(env, rt_t)
    if !AsyncGenPeekOrPopInto(env, word.RefIndex(t.Load(&*env.vs, gen_slot)), true, &rt_t, 0) {
        return word.Undefined
    }
    ir := CreateIterResultObject(env, t.Load(&*env.vs, val_slot), done)
    if word.IsSentinel(ir) {
        return ir
    }
    rt_t.Store(mut *env.vs, 5, ir)
    p := rt_t.Load(&*env.vs, u64(AsyncReqOffPromise))
    res_fn := rt_t.Load(&*env.vs, u64(AsyncReqOffResolve))
    return SettleCapability(env, p, res_fn, false, rt_t.Load(&*env.vs, 5))
}

AsyncGenRejectHead(env: mut Env, t: &Temps, gen_slot: u64, err_slot: u64): word.Value {
    rt_t := ReserveTop(env, 5) else {
        return word.Exc
    }
    defer Release(env, rt_t)
    if !AsyncGenPeekOrPopInto(env, word.RefIndex(t.Load(&*env.vs, gen_slot)), true, &rt_t, 0) {
        return word.Undefined
    }
    p := rt_t.Load(&*env.vs, u64(AsyncReqOffPromise))
    rej_fn := rt_t.Load(&*env.vs, u64(AsyncReqOffReject))
    return SettleCapability(env, p, rej_fn, true, t.Load(&*env.vs, err_slot))
}

// ECMA-262 27.6.1.2-4 %AsyncGeneratorPrototype%.{next, throw, return} (ALWAYS returns a Promise!).
AsyncGenProtoMethodNative(env: mut Env, fp: u64, mode: i32): word.Value {
    this_v := env.vs.ReadReg(fp, 0)
    arg := Arg(&*env, fp, 0)
    // Temps: 0=this, 1=arg, 2=cap_p, 3=cap_res, 4=cap_rej.
    init_agp := [this_v, arg, PromiseConstructorOf(&*env), word.Undefined, word.Undefined]
    t := ReserveTopWith(env, &init_agp) else {
        return word.Exc
    }
    defer Release(env, t)
    made := NewPromiseCapability(env, &t, 2, false)
    if word.IsSentinel(made) {
        return made
    }
    if !IsGeneratorObj(&*env, t.Load(&*env.vs, 0)) || GenKindOfHeader(GenHeaderOf(&*env, word.RefIndex(t.Load(&*env.vs, 0)))) != GenKindAsyncGen {
        // ECMA-262 27.6.3.3 AsyncGeneratorValidate: reject returned promise with TypeError (never sync throw!).
        _ = ThrowIn(env, ErrorKind.TypeError, "Method AsyncGenerator.prototype method called on incompatible receiver")
        err_v := env.s.agent_cx.pending
        env.s.agent_cx.pending = word.Undefined
        sr := CapReject(env, &t, 2, err_v)
        if word.IsSentinel(sr) {
            return sr
        }
        return t.Load(&*env.vs, 2)
    }
    enq := AsyncGenEnqueue(env, &t, 0, mode, 1, 2)
    if word.IsSentinel(enq) {
        return enq
    }
    state := GenStateOfHeader(GenHeaderOf(&*env, word.RefIndex(t.Load(&*env.vs, 0))))
    if state != GenStateExecuting && state != GenStateAwaitingReturn {
        pump := AsyncGenResumeNext(env, t.Load(&*env.vs, 0))
        if word.IsSentinel(pump) {
            return pump
        }
    }
    return t.Load(&*env.vs, 2)
}

// ECMA-262 27.6.3.6 AsyncGeneratorResumeNext: drains queued requests one at a time.
AsyncGenResumeNext(env: mut Env, gen_w: word.Value): word.Value {
    // Temps: 0=gen, 1=unused, 2=val, 3..7=peeked request [mode, val, promise, resolve, reject].
    init_rn := [gen_w, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined]
    t := ReserveTopWith(env, &init_rn) else {
        return word.Exc
    }
    defer Release(env, t)
    for {
        hdr := GenHeaderOf(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
        var state := GenStateOfHeader(hdr)
        flags := GenFlagsOfHeader(hdr)
        if state == GenStateExecuting || state == GenStateAwaitingReturn {
            return word.Undefined
        }
        if !AsyncGenPeekOrPopInto(env, word.RefIndex(t.Load(&*env.vs, 0)), false, &t, 3) {
            return word.Undefined
        }
        t.Store(mut *env.vs, 2, t.Load(&*env.vs, 3 +% u64(AsyncReqOffVal)))

        if state == GenStateSuspendedStart && word.UnboxInt32(t.Load(&*env.vs, 3 +% u64(AsyncReqOffMode))) != lumen.ResumeNext {
            _ = SetGenHeader(env, &t, 0, GenKindAsyncGen, GenStateCompleted, flags)
            _ = GenSlotSetRaw(env, &t, 0, GenSlotSavedRegs, word.Undefined)
            state = GenStateCompleted
        }
        if state == GenStateCompleted {
            if word.UnboxInt32(t.Load(&*env.vs, 3 +% u64(AsyncReqOffMode))) == lumen.ResumeNext {
                t.Store(mut *env.vs, 2, word.Undefined)
                r := AsyncGenResolveHead(env, &t, 0, 2, true)
                if word.IsSentinel(r) {
                    return r
                }
                continue
            }
            if word.UnboxInt32(t.Load(&*env.vs, 3 +% u64(AsyncReqOffMode))) == lumen.ResumeThrow {
                r := AsyncGenRejectHead(env, &t, 0, 2)
                if word.IsSentinel(r) {
                    return r
                }
                continue
            }
            // mode == ResumeReturn on Completed / SuspendedStart: AsyncGeneratorAwaitReturn (27.6.3.5).
            return AsyncGenAwaitReturn(env, &t, 0, 2)
        }

        // SuspendedStart (with Next) or SuspendedYield (with any mode): resume generator body!
        _ = GenSlotSetRaw(env, &t, 0, GenSlotResumeMode, t.Load(&*env.vs, 3 +% u64(AsyncReqOffMode)))
        _ = GenSlotSetFrom(env, &t, 0, GenSlotResumeVal, 2)
        _ = SetGenHeader(env, &t, 0, GenKindAsyncGen, GenStateExecuting, flags)

        callee := GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, 0)), GenSlotCallee)
        prev_realm := SwitchEnvToCalleeRealm(env, callee)
        ray := env.ray else {
            RestoreEnvFromCalleeRealm(env, prev_realm)
            return InternalIn(env)
        }
        frame_fp := PushAndRestoreGenFrame(env, &t, 0) else {
            RestoreEnvFromCalleeRealm(env, prev_realm)
            return word.Exc
        }
        rpc_w := GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, 0)), GenSlotResumePc)
        resume_pc := Trunc[u32](UnboxU64Num(rpc_w))
        res := ray.RunIn(env, frame_fp, resume_pc)
        is_term := res == word.Term
        RestoreEnvFromCalleeRealm(env, prev_realm)
        if is_term {
            return word.Term
        }
        return word.Undefined
    }
}

// ECMA-262 27.6.3.5 AsyncGeneratorAwaitReturn(generator): awaits return value before settling head request.
AsyncGenAwaitReturn(env: mut Env, t: &Temps, gen_slot: u64, val_slot: u64): word.Value {
    g0 := t.Load(&*env.vs, gen_slot)
    flags := GenFlagsOfHeader(GenHeaderOf(&*env, word.RefIndex(g0)))
    _ = SetGenHeader(env, t, gen_slot, GenKindAsyncGen, GenStateAwaitingReturn, flags)
    // Temps: 0=gen, 1=p_ctor/promise, 2=on_f, 3=on_r, 4=val, 5=u0, 6=u1, 7=u2.
    init_at := [t.Load(&*env.vs, gen_slot), PromiseConstructorOf(&*env), word.Undefined, word.Undefined, t.Load(&*env.vs, val_slot), word.Undefined, word.Undefined, word.Undefined]
    at := ReserveTopWith(env, &init_at) else {
        return word.Exc
    }
    defer Release(env, at)
    p := PromiseResolve(env, &at, 1)
    if word.IsSentinel(p) {
        if p == word.Term {
            return word.Term
        }
        MaterializePendingError(env)
        err_v := env.s.agent_cx.pending
        env.s.agent_cx.pending = word.Undefined
        at.Store(mut *env.vs, 4, err_v)
        _ = SetGenHeader(env, &at, 0, GenKindAsyncGen, GenStateCompleted, flags)
        r := AsyncGenRejectHead(env, &at, 0, 4)
        if word.IsSentinel(r) {
            return r
        }
        return AsyncGenResumeNext(env, at.Load(&*env.vs, 0))
    }
    at.Store(mut *env.vs, 1, p)
    on_f := NewPromiseFunction(env, KindAsyncGenReturnFulfill, 1, 2, &at, 0)
    if word.IsSentinel(on_f) {
        return on_f
    }
    at.Store(mut *env.vs, 2, on_f)
    on_r := NewPromiseFunction(env, KindAsyncGenReturnReject, 1, 2, &at, 0)
    if word.IsSentinel(on_r) {
        return on_r
    }
    at.Store(mut *env.vs, 3, on_r)
    return PerformPromiseThen(env, &at, 1, 5)
}

AsyncGenAwaitReturnSettleNative(env: mut Env, fp: u64, is_reject: bool): word.Value {
    gen_w := PromiseSlot(env, fp, 1)
    arg := Arg(&*env, fp, 0)
    if !IsGeneratorObj(&*env, gen_w) {
        return word.Undefined
    }
    init_as := [gen_w, arg]
    t := ReserveTopWith(env, &init_as) else {
        return word.Exc
    }
    defer Release(env, t)
    flags := GenFlagsOfHeader(GenHeaderOf(&*env, word.RefIndex(t.Load(&*env.vs, 0))))
    _ = SetGenHeader(env, &t, 0, GenKindAsyncGen, GenStateCompleted, flags)
    r := if is_reject { AsyncGenRejectHead(env, &t, 0, 1) } else { AsyncGenResolveHead(env, &t, 0, 1, true) }
    if word.IsSentinel(r) {
        return r
    }
    return AsyncGenResumeNext(env, t.Load(&*env.vs, 0))
}
