// Why: sync generators, async functions, and async generators suspend and resume frame
// registers, promises, and execution state across yields and awaits.
// What: internal runtime execution helpers for Generator, AsyncFunction, and AsyncGenerator.
// How: an InstanceSuspension points to separate traced lists for live frame
// registers and the async request queue. Either list can outlive the other.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape

// Generators, Async Functions, and Async Generators runtime execution (ECMA-262 27.5, 27.6, 27.7; O06 Step 6).
// The request queue can survive frame completion. Each half of the second
// word is a traced cage index. Neither list is a JavaScript value.

/// Signature for the generator state word.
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
const GenFlagAwaitYield: u32 = 1 << 1
// A simple yield lets its caller wrap the returned value using the two
// existing roots. A delegated yield already provides an iterator result.
const GenFlagWrapYield: u32 = 1 << 2

const OffGenHeader: u64 = 16
const OffGenAsyncQueue: u64 = 24
const OffGenStateRef: u64 = 28
const GenCellBytes: u64 = 32

// Fixed prefix of the traced state list. The tail is the function's
// suspendable frame in VM order. A missing argc means no saved frame yet.
const GenStateLen: u32 = 18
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
const GenSlotAwaitJob: u32 = 14
const FrameArgc: u32 = 15
const FrameArity: u32 = 16
const FrameRegs: u32 = 17

PackGenHeader(kind: u32, state: u32, flags: u32): u64 {
    return MagicGeneratorHigh | (u64(kind & 0xF) << 24) | (u64(state & 0xFF) << 16) | u64(flags & 0xFFFF)
}

GeneratorCell(env: &Env, v: word.Value): ?trusted.CellReader {
    if !word.IsObject(v) { return none }
    header := env.s.bt.ReadCell(env.s.c, word.RefIndex(v), cage.ObjectHeaderBytes) else { return none }
    if env.ss.Table().Ref(header.U32(cage.OffShapeId)).Header().instance_type != cell.InstanceSuspension { return none }
    owner_cell := header.Resize(GenCellBytes) else { return none }
    if (owner_cell.Value(OffGenHeader) & MagicGeneratorMask) != MagicGeneratorHigh { return none }
    return some(owner_cell)
}

GeneratorHeader(env: &Env, v: word.Value, kind: u32): ?u64 {
    owner := GeneratorCell(env, v) else { return none }
    header := owner.Value(OffGenHeader)
    return if GenKindOfHeader(header) == kind { some(header) } else { none }
}

IsGeneratorObj(env: &Env, v: word.Value): bool {
    return GeneratorCell(env, v).IsSome()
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

const GenInitAsyncSlots: int = 14

// Writes all initial AsyncFunction suspension slots in one state lookup (`CellInitWords` when nursery-resident,
// single-lookup `StoreValue` fallback if `AllocGeneratorObj` promoted the state list).
InitAsyncStartSlots(env: mut Env, t: &Temps, cells: u32, fn_idx: u32, dest_reg: u32, fp: u64): bool {
    g_idx := word.RefIndex(t.Load(&*env.vs, 5))
    st := env.s.bt.CellLoadRef32(env.s.c, g_idx, GenCellBytes, OffGenStateRef)
    if st == 0 {
        return false
    }
    st_sz := closure.CaptureListBytes(GenStateLen +% cells)
    callee := t.Load(&*env.vs, 0)
    nt := t.Load(&*env.vs, 1)
    prom := t.Load(&*env.vs, 2)
    res := t.Load(&*env.vs, 3)
    rej := t.Load(&*env.vs, 4)
    fn_w := BoxU64Num(u64(fn_idx))
    reg_w := word.BoxInt32(Trunc[i32](dest_reg))
    fp_w := BoxU64Num(fp)
    if halo.IndexInNursery(&*env.s.bt, st) {
        var words: [GenInitAsyncSlots]u64 = [
            callee, nt, word.Undefined, prom, res, rej, word.Undefined, word.Undefined,
            fn_w, word.Undefined, word.Undefined, word.Undefined, reg_w, fp_w,
        ]
        return env.s.bt.CellInitWords(env.s.c, st, st_sz, closure.OffCaptureListWords, words[0..GenInitAsyncSlots])
    }
    return StoreAsyncStartSlotFrom(env, t, st_sz, GenSlotPromise, 2) &&
        StoreAsyncStartSlotFrom(env, t, st_sz, GenSlotResolve, 3) &&
        StoreAsyncStartSlotFrom(env, t, st_sz, GenSlotReject, 4) &&
        StoreAsyncStartSlotFrom(env, t, st_sz, GenSlotCallee, 0) &&
        StoreAsyncStartSlotFrom(env, t, st_sz, GenSlotNewTarget, 1) &&
        StoreAsyncStartSlotRaw(env, t, st_sz, GenSlotFnIndex, BoxU64Num(u64(fn_idx))) &&
        StoreAsyncStartSlotRaw(env, t, st_sz, GenSlotGenReg, word.BoxInt32(Trunc[i32](dest_reg))) &&
        StoreAsyncStartSlotRaw(env, t, st_sz, GenSlotActiveFp, BoxU64Num(fp))
}

StoreAsyncStartSlotFrom(env: mut Env, t: &Temps, st_sz: u64, slot: u32, val_slot: u64): bool {
    var h := HeapOf(mut *env.s)
    st := h.LoadU32(word.RefIndex(t.Load(&*env.vs, 5)), GenCellBytes, OffGenStateRef)
    if st == 0 {
        return false
    }
    return h.StoreValue(st, st_sz, closure.OffCaptureListWords +% (u64(slot) << 3), t.Load(&*env.vs, val_slot))
}

StoreAsyncStartSlotRaw(env: mut Env, t: &Temps, st_sz: u64, slot: u32, raw_w: u64): bool {
    var h := HeapOf(mut *env.s)
    st := h.LoadU32(word.RefIndex(t.Load(&*env.vs, 5)), GenCellBytes, OffGenStateRef)
    if st == 0 {
        return false
    }
    return h.StoreValue(st, st_sz, closure.OffCaptureListWords +% (u64(slot) << 3), raw_w)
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

// Allocate state and saved frame together. Nothing inside the list is a raw cage pointer.
AllocGeneratorObj(env: mut Env, kind: u32, proto_w: word.Value, cells: u32): word.Value {
    t := ReserveTopWith(env, &[proto_w, word.Undefined, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    var h1 := HeapOf(mut *env.s)
    st_idx := closure.EmptyCaptureList(mut h1, GenStateLen +% cells) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(st_idx))

    key := shape.MakeRootShapeKey(cell.InstanceSuspension, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, cell.SuspensionWords, env.realm.Subspace(), 0)
    sid := env.ss.GetOrCreateRootShape(none, key) else err {
        return Fault(env, err)
    }
    rec := env.ss.GetShape(sid)
    var h2 := HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h2, sid, &rec, elements.KindPackedAny, &closure.NoSlots) else err {
        return Fault(env, err)
    }
    if !h2.StoreRaw64(o.idx, o.size, OffGenHeader, PackGenHeader(kind, GenStateExecuting, 0)) ||
        !h2.InitRef32(o.idx, o.size, OffGenAsyncQueue, 0) ||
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

// A validated owner is usable only until the next safepoint. Keep the
// checked state reader for the non-allocating yield path.
struct FrameOwner {
    reg: u32
    header: u64
    state: u32
    data: trusted.CellReader
    has_frame: bool
    arity: u32
    regs: u32
    previous_pc: u32
    same_this: bool
}

// Validate ownership even on a hint hit. A nested call can overwrite
// the hint, and VM stack addresses are reused after every return.
OwnsGenFrame(env: &Env, fp: u64, r: u32, arity: u32, regs: u32): ?FrameOwner {
    v := env.vs.ReadReg(fp, r)
    owner_cell := GeneratorCell(env, v) else { return none }
    header := owner_cell.Value(OffGenHeader)
    if GenStateOfHeader(header) != GenStateExecuting { return none }
    st := owner_cell.U32(OffGenStateRef)
    state := env.s.bt.ReadCell(env.s.c, st, closure.CaptureListBytes(GenStateLen)) else { return none }
    reg := GenField(&state, GenSlotGenReg)
    active := GenField(&state, GenSlotActiveFp)
    if word.IsInt32(reg) && word.UnboxInt32(reg) == Trunc[i32](r) && !word.IsUndefined(active) && UnboxU64Num(active) == fp {
        pc := GenField(&state, GenSlotSuspendPc)
        return some(FrameOwner(
            reg: r, header: header, state: st, data: state, arity: arity, regs: regs,
            has_frame: word.IsInt32(GenField(&state, FrameArgc)),
            previous_pc: if word.IsUndefined(pc) { u32(0xFFFF_FFFF) } else { Trunc[u32](UnboxU64Num(pc)) },
            same_this: GenField(&state, GenSlotThis) == env.vs.ReadReg(fp, 0),
        ))
    }
    return none
}

FindFrameOwner(env: mut Env, fp: u64): ?FrameOwner {
    fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
    e := env.code.GetFunction(fn_idx) else {
        return none
    }
    arity := u32(e.Arity())
    regs := u32(e.Regs())
    total := arity +% regs
    hint := env.jobs.active_gen_reg
    if hint != 0 && hint <= total {
        if owner := OwnsGenFrame(&*env, fp, hint, arity, regs) { return some(owner) }
    }
    var r: u32 = 1
    for r <= total {
        if r != hint {
            if owner := OwnsGenFrame(&*env, fp, r, arity, regs) {
                env.jobs.active_gen_reg = r
                return some(owner)
            }
        }
        r = r +% 1
    }
    return none
}

// A top-level await has a module record instead of a GenStart register.
FindFrameGenerator(env: mut Env, fp: u64): ?word.Value {
    if owner := FindFrameOwner(env, fp) {
        return some(env.vs.ReadReg(fp, owner.reg))
    }
    return ModuleGenerator(&*env, fp)
}

ModuleGenerator(env: &Env, fp: u64): ?word.Value {
    fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
    if pin := env.jobs.CachedModRecPin(fn_idx) {
        tla := RecordValue(&*env, pin, ModSlotActiveAwait)
        if IsGeneratorObj(&*env, tla) {
            return some(tla)
        }
    }
    return none
}

// The VM reuses frame addresses. Scope this reference to one invocation,
// so a later module cannot resume an earlier module's completed generator.
ActiveAwaitPin(env: &Env, frame: &RestoredGen): ?u64 {
    if frame.module_frame {
        fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(frame.fp, stack.CellCodeRecord))
        return env.jobs.CachedModRecPin(fn_idx)
    }
    return none
}

// `Op.GenStart d`: allocates the generator / async function / async generator state object and writes it to `d`.
GenStartAt(env: mut Env, fp: u64, x: &Exited): Resume {
    dest_reg := Reg(x, 0)
    callee := env.vs.ReadFrameCell(fp, stack.CellCallee)
    nt := env.vs.ReadFrameCell(fp, stack.CellNewTarget)
    fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
    var fkind := lumen.FunctionKind.Normal
    var cells: u32 = 0
    if img := FrameImage(&*env.code, &*env.vs, fp) {
        if info := lumen.ImageFunction(img.Bytes()) {
            fkind = info.kind
            if lumen.ImageHasSuspensions(img.Bytes()) { cells = FrameSlotCount(&*env, fp) }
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
        g := AllocGeneratorObj(env, kind, t.Load(&*env.vs, 2), cells)
        if word.IsSentinel(g) {
            return Resume(fp: fp, pc: x.ins.pc, raise: g)
        }
        t.Store(mut *env.vs, 5, g)
    } else {
        // AsyncFunction: allocate internal InstanceSuspension + NewPromiseCapability(%Promise%).
        t.Store(mut *env.vs, 2, PromiseConstructorOf(&*env))
        made := NewPromiseCapability(env, &t, 2, false)
        if word.IsSentinel(made) {
            return Resume(fp: fp, pc: x.ins.pc, raise: made)
        }
        g := AllocGeneratorObj(env, GenKindAsyncFn, word.Undefined, cells)
        if word.IsSentinel(g) {
            return Resume(fp: fp, pc: x.ins.pc, raise: g)
        }
        t.Store(mut *env.vs, 5, g)
        env.jobs.active_gen_reg = dest_reg
        _ = InitAsyncStartSlots(env, &t, cells, fn_idx, dest_reg, fp)
        env.vs.WriteReg(fp, dest_reg, t.Load(&*env.vs, 5))
        return Resume(fp: fp, pc: x.next, raise: word.Undefined)
    }

    _ = GenSlotSetFrom(env, &t, 5, GenSlotCallee, 0)
    _ = GenSlotSetFrom(env, &t, 5, GenSlotNewTarget, 1)
    _ = GenSlotSetRaw(env, &t, 5, GenSlotFnIndex, BoxU64Num(u64(fn_idx)))
    env.jobs.active_gen_reg = dest_reg
    _ = GenSlotSetRaw(env, &t, 5, GenSlotGenReg, word.BoxInt32(Trunc[i32](dest_reg)))
    _ = GenSlotSetRaw(env, &t, 5, GenSlotActiveFp, BoxU64Num(fp))
    env.vs.WriteReg(fp, dest_reg, t.Load(&*env.vs, 5))
    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
}

// A delegated sync yield preserves the actual IteratorResult, including
// its identity and any deferred value getter. Plain yield wraps its value.
YieldAt(env: mut Env, fp: u64, x: &Exited, delegated: bool): Resume {
    dest_reg := Reg(x, 0)
    owner := FindFrameOwner(env, fp) else {
        return Resume(fp: fp, pc: x.ins.pc, raise: InternalIn(env))
    }
    if owner.has_frame && GenKindOfHeader(owner.header) == GenKindSync && (GenFlagsOfHeader(owner.header) & GenFlagInitialReturned) != 0 {
        return SuspendSync(env, fp, x, &owner, delegated)
    }
    init_y := [env.vs.ReadReg(fp, owner.reg), In(&*env, fp, x, 1)]
    t := ReserveTopWith(env, &init_y) else {
        return Resume(fp: fp, pc: x.ins.pc, raise: word.Exc)
    }

    sv := SaveFrameIntoGen(env, fp, &t, x, dest_reg)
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
    if delegated {
        return Resume(fp: SuspendReturnFp, pc: 0, raise: val_saved)
    }
    if kind == GenKindSync {
        // The caller owns the generator. The result helper roots the value.
        return Resume(fp: SuspendReturnFp, pc: 0, raise: CreateIterResultObject(env, val_saved, false))
    }
    // Re-root across post-pop allocations (`CreateIterResultObject` / `AsyncGenResolveNext`).
    init_y2 := [gen_saved, val_saved, word.Undefined, word.Undefined]
    t2 := ReserveTopWith(env, &init_y2) else {
        return Resume(fp: SuspendReturnFp, pc: 0, raise: word.Exc)
    }
    defer Release(env, t2)
    // AsyncGenerator yield: resolve head queued request with `{ value, done: false }` and pump next queued request.
    return Resume(fp: SuspendReturnFp, pc: 0, raise: ResolveYield(env, &t2, none))
}

// The value and result of the previous request can use the next
// request's slots. Only the generator survives both operations.
ResolveYield(env: mut Env, t: &Temps, cache: ?mut RayFrameCache): word.Value {
    res := ResolveRequestIn(env, t, 0, t, 1, false)
    if word.IsSentinel(res) { return res }
    return AsyncGenResumeNextIn(env, *t, cache, none)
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
    // The frame now owns the resumption value. Do not pin it for the
    // lifetime of the generator if it is dead at the next suspension.
    if word.IsReference(rval) {
        if st := GenStateListIdx(&*env, g_idx) {
            var h := HeapOf(mut *env.s)
            _ = h.StoreValue(st, closure.CaptureListBytes(GenStateLen), closure.CaptureListBytes(GenSlotResumeVal), word.Undefined)
        }
    }
    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
}

// `Op.Await d, s, i`: suspends an async function, async generator, or top-level-await module on `PromiseResolve(s)`.
AwaitAt(env: mut Env, fp: u64, x: &Exited): Resume {
    var gen_w := word.Undefined
    if owner := FindFrameOwner(env, fp) {
        if source := AwaitSourceOf(env, fp, x, &owner) {
            return SuspendAwait(env, fp, x, &owner, source)
        }
        gen_w = env.vs.ReadReg(fp, owner.reg)
    } else if found := ModuleGenerator(&*env, fp) {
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
        g := AllocGeneratorObj(env, GenKindAsyncFn, word.Undefined, FrameSlotCount(&*env, fp))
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

    // Await step 2 can execute a promise's constructor getter. Its throw
    // belongs to the current try/catch, before suspending or popping fp.
    // 0 generator, 1..3 PromiseResolve capability, 4 input.
    init_aw := [gen_w, PromiseConstructorOf(&*env), word.Undefined, word.Undefined, In(&*env, fp, x, 1)]
    t := ReserveTopWith(env, &init_aw) else {
        return Resume(fp: fp, pc: x.ins.pc, raise: word.Exc)
    }
    direct := AwaitPlainValue(env, &t)
    queued_value := direct && CanQueueAwait(&*env)
    prepared := if queued_value { word.Undefined } else { PrepareAwait(env, &t, direct) }
    if word.IsSentinel(prepared) {
        term := prepared == word.Term
        Release(env, t)
        return Resume(fp: fp, pc: x.ins.pc, raise: if term { word.Term } else { word.Exc })
    }
    hdr := GenHeaderOf(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
    kind := GenKindOfHeader(hdr)
    var flags := GenFlagsOfHeader(hdr)
    var suspension := *x
    if direct {
        if y := ForwardYield(env, fp, x, kind, flags) {
            suspension = y
            flags = flags | GenFlagAwaitYield
        }
    }
    sv := SaveFrameIntoGen(env, fp, &t, &suspension, Reg(&suspension, 0))
    if word.IsSentinel(sv) {
        is_term := sv == word.Term
        Release(env, t)
        return Resume(fp: fp, pc: x.ins.pc, raise: if is_term { word.Term } else { word.Exc })
    }
    then_r := if queued_value {
        QueueAwait(env, t.Load(&*env.vs, 0), t.Load(&*env.vs, 4))
    } else {
        LinkAwait(env, &t, direct)
    }
    if word.IsSentinel(then_r) {
        term := then_r == word.Term
        _ = GenSlotSetRaw(env, &t, 0, GenSlotActiveFp, BoxU64Num(fp))
        Release(env, t)
        return Resume(fp: fp, pc: x.ins.pc, raise: if term { word.Term } else { word.Exc })
    }
    was_initial := (flags & GenFlagInitialReturned) == 0
    // Keep an async generator executing so concurrent .next() calls queue.
    next_state := if kind == GenKindAsyncGen { GenStateExecuting } else { GenStateSuspendedYield }
    _ = SetGenHeader(env, &t, 0, kind, next_state, flags | GenFlagInitialReturned)
    ret := if was_initial && kind == GenKindAsyncFn {
        GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, 0)), GenSlotPromise)
    } else { word.Undefined }
    ReleaseAndPopGenFrame(mut *env.s.agent_cx, mut *env.vs, t, fp)
    return Resume(fp: SuspendReturnFp, pc: 0, raise: ret)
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
    DiscardGenExecution(env, &t0)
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

// A refused frame push has no script completion. Move its error into
// scanned storage before settlement can call a rejection tracker.
TakeResumeError(env: mut Env, t: &Temps, slot: u64): word.Value {
    if TermPending(&*env) || HeapLost(&*env) { return word.Term }
    MaterializePendingError(env)
    if TermPending(&*env) || HeapLost(&*env) { return word.Term }
    if !word.IsObject(env.s.agent_cx.pending) { return word.Exc }
    t.Store(mut *env.vs, slot, env.s.agent_cx.pending)
    env.s.agent_cx.pending = word.Undefined
    return word.Undefined
}

// Resume after exactly one reaction job, with the original completion.
AsyncResume(env: mut Env, t: Temps, is_reject: bool, cache: ?mut RayFrameCache): word.Value {
    hdr := GenHeaderOf(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
    kind := GenKindOfHeader(hdr)
    flags := GenFlagsOfHeader(hdr) & ~GenFlagAwaitYield
    forward := (GenFlagsOfHeader(hdr) & GenFlagAwaitYield) != 0
    var prev_realm: ?u32 = none
    if env.realm.SecondaryRealmCount() != 0 {
        callee := GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, 0)), GenSlotCallee)
        prev_realm = SwitchEnvToCalleeRealm(env, callee)
    }
    defer RestoreEnvFromCalleeRealm(env, prev_realm)
    ray := env.ray else {
        return InternalIn(env)
    }
    if forward {
        SafepointIfDue(env)
        if HeapLost(&*env) { return word.Term }
        if !env.pk.Pending() && ray.run_env.IsSome() {
            _ = SetGenHeader(env, &t, 0, kind, GenStateSuspendedYield, flags)
            if kind == GenKindAsyncGen {
                if advanced := TryAdvanceYield(env, t) {
                    match advanced {
                        .ResumeNext { return AsyncGenResumeNextIn(env, t, cache, some(flags)) }
                        .Done(status) { return status }
                    }
                }
            }
            return ResolveYield(env, &t, cache)
        }
    }
    frame := PushAndRestoreGenFrame(env, &t, 0) else {
        // The reaction has already been consumed. No caller can retry it.
        // Complete the continuation and settle the requests it owns.
        failure := TakeResumeError(env, &t, 1)
        if word.IsSentinel(failure) { return failure }
        _ = SetGenHeader(env, &t, 0, kind, GenStateCompleted, flags)
        DiscardGenExecution(env, &t)
        return FinishAsyncAbrupt(env, &t, 0, 1)
    }
    _ = SetGenHeader(env, &t, 0, kind, GenStateExecuting, flags)
    frame_fp := frame.fp
    owner := ActiveAwaitPin(&*env, &frame)
    if pin := owner {
        _ = StoreModuleState(env, pin, ModSlotActiveAwait, t.Load(&*env.vs, 0))
    }
    defer {
        if pin := owner {
            _ = StoreModuleState(env, pin, ModSlotActiveAwait, word.Undefined)
        }
    }
    var res := word.Undefined
    if forward {
        // An interrupt arrived while queued. Enter Ray at Yield so the
        // ordinary entry poll and debugger see the correct instruction.
        if y := Decode(env, frame_fp, frame.suspend_pc) {
            env.vs.WriteReg(frame_fp, Reg(&y, 1), t.Load(&*env.vs, 1))
        }
        res = ray.RunIn(env, frame_fp, frame.suspend_pc)
    } else if is_reject {
        env.s.agent_cx.pending = t.Load(&*env.vs, 1)
        res = ray.RunInWithRaise(env, frame_fp, frame.suspend_pc, word.Exc)
    } else {
        env.vs.WriteReg(frame_fp, frame.dest_reg, t.Load(&*env.vs, 1))
        res = ray.RunWithCache(env, frame_fp, frame.resume_pc, cache)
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
            DiscardGenExecution(env, &t)
            _ = FinishAsyncAbrupt(env, &t, 0, 1)
        } else if kind == GenKindAsyncFn {
            t.Store(mut *env.vs, 1, res)
            _ = SetGenHeader(env, &t, 0, kind, GenStateCompleted, flags)
            DiscardGenExecution(env, &t)
            _ = FinishAsyncNormal(env, &t, 0, 1)
        }
    }
    return word.Undefined
}

// ECMA-262 27.5.1.2-4 %GeneratorPrototype%.{next, throw, return} (`mode`: 0=Next, 1=Throw, 2=Return).
GenProtoMethodNative(env: mut Env, fp: u64, mode: i32): word.Value {
    t := NativeOperands(&*env, fp)
    hdr := GeneratorHeader(&*env, t.Load(&*env.vs, 0), GenKindSync) else {
        return ThrowIn(env, ErrorKind.TypeError, "Method Generator.prototype method called on incompatible receiver")
    }
    state := GenStateOfHeader(hdr)
    flags := GenFlagsOfHeader(hdr) & ~GenFlagWrapYield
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
        DiscardGenExecution(env, &t)
        if mode == lumen.ResumeThrow {
            env.s.agent_cx.pending = t.Load(&*env.vs, 1)
            return word.Exc
        }
        return CreateIterResultObject(env, t.Load(&*env.vs, 1), true)
    }

    var prev_realm: ?u32 = none
    if env.realm.SecondaryRealmCount() != 0 {
        callee := GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, 0)), GenSlotCallee)
        prev_realm = SwitchEnvToCalleeRealm(env, callee)
    }
    defer RestoreEnvFromCalleeRealm(env, prev_realm)

    ray := env.ray else {
        return InternalIn(env)
    }
    frame := PushAndRestoreGenFrame(env, &t, 0) else {
        return word.Exc
    }
    // A refused push has not entered the body. Leave the suspension
    // intact so a caller with more stack space can retry the operation.
    _ = SetGenHeader(env, &t, 0, GenKindSync, GenStateExecuting, flags)
    start := ResumeYieldAt(env, &ray, &frame, &t, mode, 1)
    res := ray.RunIn(env, frame.fp, start)
    if word.IsSentinel(res) {
        term := res == word.Term
        _ = SetGenHeader(env, &t, 0, GenKindSync, GenStateCompleted, flags)
        DiscardGenExecution(env, &t)
        return if term { word.Term } else { word.Exc }
    }

    after := GenHeaderOf(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
    // A delegated yield returns the actual iterator result, preserving
    // its identity and any getters. A plain yield needs only fresh storage.
    if (GenFlagsOfHeader(after) & GenFlagWrapYield) != 0 {
        return CreateIterResultObject(env, res, false)
    }
    if GenStateOfHeader(after) != GenStateExecuting { return res }
    // The final value must survive clearing the generator's execution
    // context. Only completion needs its own result roots.
    result := ReserveTopWith(env, &[res, word.Undefined]) else { return word.Exc }
    defer Release(env, result)
    _ = SetGenHeader(env, &t, 0, GenKindSync, GenStateCompleted, flags)
    DiscardGenExecution(env, &t)
    return CreateIterResultIn(env, &result, 0, 1, true)
}

// LV11 requires GenResumeMode as the first instruction after Yield. Copy
// the completion from its caller roots straight into the restored frame.
// The debugger needs to see that instruction, so it keeps the slot path.
ResumeYieldAt(env: mut Env, ray: &RayEntry, frame: &RestoredGen, t: &Temps, mode: i32, value: u64): u32 {
    if ray.run_env.IsSome() && !env.pk.Pending() {
        if x := Decode(env, frame.fp, frame.resume_pc) {
            if x.ins.op == ops.Op.GenResumeMode {
                env.vs.WriteReg(frame.fp, Reg(&x, 0), word.BoxInt32(mode))
                env.vs.WriteReg(frame.fp, Reg(&x, 1), t.Load(&*env.vs, value))
                return x.next
            }
        }
    }
    _ = GenSlotSetRaw(env, t, 0, GenSlotResumeMode, word.BoxInt32(mode))
    _ = GenSlotSetFrom(env, t, 0, GenSlotResumeVal, value)
    return frame.resume_pc
}
