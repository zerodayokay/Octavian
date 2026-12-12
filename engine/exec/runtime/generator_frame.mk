// Why: A suspended generator owns one frame of constant shape. Dead
// temporaries must not keep previous expressions alive across a yield.
// What: SaveFrameIntoGen, PushAndRestoreGenFrame and DiscardGenExecution.
// How: Reuse a traced capture list, read the verified Lumen liveness map
// in place and use normal write barriers for all replacement values.

import oct_front.lumen
import oct_heap.barrier
import oct_heap.cage
import oct_heap.roots
import oct_heap.trusted
import oct_heap.stack
import oct_heap.word
import oct_object.closure
import oct_object.string
import std.math

// The frame prefix is invariant across suspensions of one invocation.
// Arguments follow, then local registers, then any overflow arguments.
const FrameArgc: u32 = 0
const FrameArity: u32 = 1
const FrameRegs: u32 = 2
const FrameHeaderWords: u32 = 3

// Only the initial suspension allocates. The source frame and the
// generator in t[0] remain rooted until the list is installed.
MakeSavedFrame(env: mut Env, t: &Temps, argc: u32, arity: u32, regs: u32, len: u32): word.Value {
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    words := sc.Slice[word.Value](int(len)) else {
        return Fault(env, OutOfMemory)
    }
    words[int(FrameArgc)] = word.BoxInt32(Trunc[i32](argc))
    words[int(FrameArity)] = word.BoxInt32(Trunc[i32](arity))
    words[int(FrameRegs)] = word.BoxInt32(Trunc[i32](regs))
    for i in int(FrameHeaderWords)..int(len) {
        words[i] = word.Undefined
    }
    var h := HeapOf(mut *env.s)
    saved := closure.NewCaptureList(mut h, words[..]) else err {
        return Fault(env, err)
    }
    st := h.LoadU32(word.RefIndex(t.Load(&*env.vs, 0)), GenCellBytes, OffGenStateRef)
    if !h.StoreValue(st, closure.CaptureListBytes(GenStateLen), closure.CaptureListBytes(GenSlotSavedRegs), word.EncodeObjectUnchecked(saved)) {
        return InternalIn(env)
    }
    return word.Undefined
}

// The only mutable words in the saved list are the argument and register
// cells. A dead register is overwritten, including when it was live at a
// different suspension point of this same generator.
SaveFrameIntoGen(env: mut Env, fp: u64, t: &Temps, x: &Exited, dest_reg: u32): word.Value {
    fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
    e := env.code.GetFunction(fn_idx) else {
        return InternalIn(env)
    }
    argc := Trunc[u32](env.vs.ReadFrameCell(fp, stack.CellArgc))
    arity := u32(e.Arity())
    regs := u32(e.Regs())
    max_args := if argc > arity { argc } else { arity }
    cells := regs +% max_args
    len := cells +% FrameHeaderWords
    var st := GenStateListIdx(&*env, word.RefIndex(t.Load(&*env.vs, 0))) else {
        return InternalIn(env)
    }
    var saved := CaptureListAtIn(&*env, st, GenStateLen, GenSlotSavedRegs)
    if !word.IsObject(saved) {
        made := MakeSavedFrame(env, t, argc, arity, regs, len)
        if word.IsSentinel(made) {
            return made
        }
        if !GenSlotSetRaw(env, t, 0, GenSlotFnIndex, BoxU64Num(u64(fn_idx))) {
            return InternalIn(env)
        }
        st = GenStateListIdx(&*env, word.RefIndex(t.Load(&*env.vs, 0))) else {
            return InternalIn(env)
        }
        saved = CaptureListAtIn(&*env, st, GenStateLen, GenSlotSavedRegs)
    }
    if !SaveFrameWords(env, fp, st, word.RefIndex(saved), x, dest_reg, arity, regs, len) {
        return InternalIn(env)
    }
    return word.Undefined
}

// No allocation or script while borrowing both frame and image. The
// suspension map covers only registers, never the argument areas.
SaveFrameWords(env: mut Env, fp: u64, st: u32, saved: u32, x: &Exited, dest_reg: u32, arity: u32, regs: u32, len: u32): bool {
    img := FrameImage(&*env.code, &*env.vs, fp) else { return false }
    row := x.ins.operands[2].val
    live := lumen.ImageSuspendMap(img.Bytes(), row, x.ins.pc, regs) else { return false }
    if !WriteSuspendedFrame(mut *env.s, &*env.vs, fp, saved, &live, arity, regs, len) {
        return false
    }
    // These slots have only ever held numbers or undefined. The receiver
    // can be a reference and must go through the ordinary write barrier.
    size := closure.CaptureListBytes(GenStateLen)
    off := [closure.CaptureListBytes(GenSlotResumePc), closure.CaptureListBytes(GenSlotSuspendPc),
        closure.CaptureListBytes(GenSlotDestReg), closure.CaptureListBytes(GenSlotActiveFp)]
    vals := [BoxU64Num(u64(x.next)), BoxU64Num(u64(x.ins.pc)), word.BoxInt32(Trunc[i32](dest_reg)), word.Undefined]
    if !env.s.bt.StoreRawFields(env.s.c, st, size, &off, &vals) { return false }
    var h := HeapOf(mut *env.s)
    return h.StoreValue(st, size, closure.CaptureListBytes(GenSlotThis), env.vs.ReadReg(fp, 0))
}

// The formal arguments, live locals, and overflow arguments of a small
// frame fit in one word. A verified function image is immutable, and its
// address is never reused by the agent. The same PC and argument span
// therefore describe exactly the same live fields on each suspension.
const CompactCells: u32 = 64
const FramePlanSlots: int = 4
struct FramePlan {
    address: uint
    pc: u32
    cells: u32
    mask: u64
}

const EmptyPlan: FramePlan = FramePlan(address: 0, pc: 0, cells: 0, mask: 0)

CompactFramePlan(env: mut Env, fp: u64, x: &Exited, arity: u32, regs: u32, cells: u32): ?FramePlan {
    img := FrameImage(&*env.code, &*env.vs, fp) else { return none }
    address := img.Ref().Addr()
    slot := int((Trunc[u32](address >> 4) ^ x.ins.pc) & u32(FramePlanSlots - 1))
    plan := env.jobs.frame_plans[slot]
    if plan.address == address && plan.pc == x.ins.pc && plan.cells == cells {
        return some(plan)
    }
    live := lumen.ImageSuspendMap(img.Bytes(), x.ins.operands[2].val, x.ins.pc, regs) else { return none }
    var mask: u64 = 0
    for i in 0..cells {
        if i < arity || i >= arity +% regs || live.KeepsReg(i -% arity) {
            mask = mask | (u64(1) << u64(i))
        }
    }
    found := FramePlan(address: address, pc: x.ins.pc, cells: cells, mask: mask)
    env.jobs.frame_plans[slot] = found
    return some(found)
}

// Only for repeated suspensions at the same verified instruction. All
// dead words were set to undefined at the preceding suspension. The
// receiver and program counters are unchanged. The list still needs
// barriers on every replacement, including during concurrent marking.
ResaveFrame(env: mut Env, fp: u64, owner: &FrameOwner, plan: &FramePlan): bool {
    size := closure.CaptureListBytes(FrameHeaderWords +% plan.cells)
    r := env.s.bt.ReadCell(env.s.c, owner.saved, size) else { return false }
    if r.U32(closure.OffCaptureListCount) != FrameHeaderWords +% plan.cells { return false }
    var pending := plan.mask
    for pending != 0 {
        i := Trunc[u32](math.TrailingZeros64(pending))
        pending = pending & (pending -% 1)
        off := closure.CaptureListBytes(i +% FrameHeaderWords)
        value := env.vs.ReadFrameCell(fp, stack.CellArgsBase +% u64(i))
        if r.Value(off) == value { continue }
        var h := HeapOf(mut *env.s)
        if !h.StoreValue(owner.saved, size, off, value) { return false }
    }
    return env.s.bt.CellStoreValue(env.s.c, owner.state, closure.CaptureListBytes(GenStateLen), closure.CaptureListBytes(GenSlotActiveFp), word.Undefined)
}

// Once a frame has its traced list, saving touches neither the allocator
// nor script. Both the generator and input stay rooted in the live frame.
SaveOwnedFrame(env: mut Env, fp: u64, x: &Exited, owner: &FrameOwner): bool {
    arity := owner.arity
    regs := owner.regs
    argc := Trunc[u32](env.vs.ReadFrameCell(fp, stack.CellArgc))
    args := if argc > arity { argc } else { arity }
    cells := args +% regs
    if cells <= CompactCells && owner.same_this && owner.previous_pc == x.ins.pc {
        plan := CompactFramePlan(env, fp, x, arity, regs, cells) else { return false }
        return ResaveFrame(env, fp, owner, &plan)
    }
    len := FrameHeaderWords +% cells
    return SaveFrameWords(env, fp, owner.state, owner.saved, x, Reg(x, 0), arity, regs, len)
}

// A started synchronous generator already owns its saved frame. Until
// that frame is saved and popped, both the generator and its yield value
// are roots in the live frame. There is no allocation or reentry between
// checking the owner and returning to the caller's top-level reservation.
SuspendSync(env: mut Env, fp: u64, x: &Exited, owner: &FrameOwner, delegated: bool): Resume {
    if !SaveOwnedFrame(env, fp, x, owner) {
        return Resume(fp: fp, pc: x.ins.pc, raise: InternalIn(env))
    }
    flags := GenFlagsOfHeader(owner.header) | if delegated { u32(0) } else { GenFlagWrapYield }
    header := PackGenHeader(GenKindSync, GenStateSuspendedYield, flags)
    idx := word.RefIndex(env.vs.ReadReg(fp, owner.reg))
    if !env.s.bt.CellStoreValue(env.s.c, idx, GenCellBytes, OffGenHeader, header) {
        return Resume(fp: fp, pc: x.ins.pc, raise: InternalIn(env))
    }
    v := In(&*env, fp, x, 1)
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, fp)
    return Resume(fp: SuspendReturnFp, pc: 0, raise: v)
}

// A short suspension typically changes only a few words in the list.
// Do not rescan or dirty unchanged references. During marking we still
// need the pre-barrier for every change, including clears.
const MaxFramePatch: int = 16

WriteSuspendedFrame(s: mut string.StrHeap, vs: &stack.VmStack, fp: u64, saved: u32, live: &lumen.SuspendMap, arity: u32, regs: u32, len: u32): bool {
    size := closure.CaptureListBytes(len)
    r := s.bt.ReadCell(s.c, saved, size) else { return false }
    if r.U32(closure.OffCaptureListCount) != len { return false }
    var offsets: [MaxFramePatch]u64 = [0; MaxFramePatch]
    var values: [MaxFramePatch]u64 = [0; MaxFramePatch]
    var n := 0
    marking := (s.agent_cx.barrier_state & barrier.BarrierStateMarkingMask) != 0
    slow := (r.U8(cage.OffGc) & cage.GcBarrier) != 0
    for i in 0..len -% FrameHeaderWords {
        keep := i < arity || i >= arity +% regs || live.KeepsReg(i -% arity)
        v := if keep { vs.ReadFrameCell(fp, stack.CellArgsBase +% u64(i)) } else { word.Undefined }
        off := closure.CaptureListBytes(i +% FrameHeaderWords)
        if r.Value(off) == v { continue }
        if marking || (slow && word.IsReference(v)) || n == MaxFramePatch {
            var h := HeapOf(s)
            if !h.StoreValue(saved, size, off, v) { return false }
        } else {
            offsets[n] = off
            values[n] = v
            n += 1
        }
    }
    return n == 0 || s.bt.StoreRawFields(s.c, saved, size, offsets[..n], values[..n])
}

// A completed iterator may still be referenced. Keep its brand, state
// and any pending requests, but release the entire execution context.
DiscardGenExecution(env: mut Env, t: &Temps) {
    var h := HeapOf(mut *env.s)
    _ = h.StoreValue(word.RefIndex(t.Load(&*env.vs, 0)), GenCellBytes, OffGenAwaitJob, word.Undefined)
    for slot in [GenSlotCallee, GenSlotNewTarget, GenSlotThis, GenSlotResumeVal, GenSlotSavedRegs, GenSlotActiveFp] {
        _ = GenSlotSetRaw(env, t, 0, slot, word.Undefined)
    }
}

struct RestoredGen {
    fp: u64
    resume_pc: u32
    suspend_pc: u32
    dest_reg: u32
    module_frame: bool
}

// PushFrame may commit VM pages but never collects on success.
// No reader survives an allocating failure or entry into user code.
PushAndRestoreGenFrame(env: mut Env, t: &Temps, gen_slot: u64): ?RestoredGen {
    g_idx := word.RefIndex(t.Load(&*env.vs, gen_slot))
    st := GenStateListIdx(&*env, g_idx) else { return BadGenFrame(env) }
    state := env.s.bt.ReadCell(env.s.c, st, closure.CaptureListBytes(GenStateLen)) else {
        return BadGenFrame(env)
    }
    saved_w := GenField(&state, GenSlotSavedRegs)
    if !word.IsObject(saved_w) {
        return BadGenFrame(env)
    }
    hdr := env.s.bt.ReadCell(env.s.c, word.RefIndex(saved_w), closure.CaptureListBytes(FrameHeaderWords)) else {
        return BadGenFrame(env)
    }
    argc_w := GenField(&hdr, FrameArgc)
    arity_w := GenField(&hdr, FrameArity)
    regs_w := GenField(&hdr, FrameRegs)
    if !word.IsInt32(argc_w) || !word.IsInt32(arity_w) || !word.IsInt32(regs_w) || word.UnboxInt32(argc_w) < 0 {
        return BadGenFrame(env)
    }
    argc := Cast[u32](word.UnboxInt32(argc_w))
    arity := Trunc[u16](word.UnboxInt32(arity_w))
    regs := Trunc[u16](word.UnboxInt32(regs_w))
    args := if argc > u32(arity) { argc } else { u32(arity) }
    len := FrameHeaderWords +% args +% u32(regs)
    if hdr.U32(closure.OffCaptureListCount) != len { return BadGenFrame(env) }
    saved := hdr.Resize(closure.CaptureListBytes(len)) else { return BadGenFrame(env) }
    fn_idx := Trunc[u32](UnboxU64Num(GenField(&state, GenSlotFnIndex)))
    callee := GenField(&state, GenSlotCallee)
    nt := GenField(&state, GenSlotNewTarget)
    this_v := GenField(&state, GenSlotThis)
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
    // The list is already in frame order, including overflow arguments
    // and undefined holes. Publish only after filling every cell (CT1).
    for i in FrameHeaderWords..len {
        env.vs.WriteFrameCell(fp, stack.CellArgsBase +% u64(i -% FrameHeaderWords), GenField(&saved, i))
    }
    env.vs.ClearFrameArgsOnly(fp)
    r := GenField(&state, GenSlotGenReg)
    env.jobs.active_gen_reg = if word.IsInt32(r) { Trunc[u32](word.UnboxInt32(r)) } else { u32(0) }
    _ = env.s.bt.CellStoreValue(env.s.c, st, closure.CaptureListBytes(GenStateLen), closure.CaptureListBytes(GenSlotActiveFp), BoxU64Num(fp))
    return some(RestoredGen(
        fp: fp,
        resume_pc: Trunc[u32](UnboxU64Num(GenField(&state, GenSlotResumePc))),
        suspend_pc: Trunc[u32](UnboxU64Num(GenField(&state, GenSlotSuspendPc))),
        dest_reg: Trunc[u32](UnboxU64Num(GenField(&state, GenSlotDestReg))),
        module_frame: word.IsInt32(r) && word.UnboxInt32(r) < 0,
    ))
}

GenField(r: &trusted.CellReader, slot: u32): word.Value {
    return r.Value(closure.CaptureListBytes(slot))
}

BadGenFrame(env: mut Env): ?RestoredGen {
    _ = InternalIn(env)
    return none
}
