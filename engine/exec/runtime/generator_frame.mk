// Why: A suspended generator owns one frame of constant shape. Dead
// temporaries must not keep previous expressions alive across a yield.
// What: SaveFrameIntoGen, PushAndRestoreGenFrame and DiscardGenExecution.
// How: Reuse a traced capture list, read the verified Lumen liveness map
// in place and use normal write barriers for all replacement values.

import oct_front.lumen
import oct_heap.roots
import oct_heap.stack
import oct_heap.word
import oct_object.closure
import oct_object.string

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
    if !word.IsObject(GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, 0)), GenSlotSavedRegs)) {
        made := MakeSavedFrame(env, t, argc, arity, regs, len)
        if word.IsSentinel(made) {
            return made
        }
    }
    if !SaveFrameWords(env, fp, t, x, arity, regs, len) {
        return InternalIn(env)
    }
    _ = GenSlotSetRaw(env, t, 0, GenSlotThis, env.vs.ReadReg(fp, 0))
    _ = GenSlotSetRaw(env, t, 0, GenSlotFnIndex, BoxU64Num(u64(fn_idx)))
    _ = GenSlotSetRaw(env, t, 0, GenSlotResumePc, BoxU64Num(u64(x.next)))
    _ = GenSlotSetRaw(env, t, 0, GenSlotSuspendPc, BoxU64Num(u64(x.ins.pc)))
    _ = GenSlotSetRaw(env, t, 0, GenSlotDestReg, word.BoxInt32(Trunc[i32](dest_reg)))
    _ = GenSlotSetRaw(env, t, 0, GenSlotActiveFp, word.Undefined)
    return word.Undefined
}

// No allocation or script while borrowing both frame and image. The
// suspension map covers only registers, never the argument areas.
SaveFrameWords(env: mut Env, fp: u64, t: &Temps, x: &Exited, arity: u32, regs: u32, len: u32): bool {
    img := FrameImage(&*env.code, &*env.vs, fp) else { return false }
    row := Trunc[u32](x.ins.operands[2].val)
    live := lumen.ImageSuspendMap(img.Bytes(), row, x.ins.pc, regs) else { return false }
    saved := word.RefIndex(GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, 0)), GenSlotSavedRegs))
    if CaptureListLenIn(&*env, saved) != len {
        return false
    }
    return WriteSuspendedFrame(mut *env.s, &*env.vs, fp, saved, &live, arity, regs, len)
}

WriteSuspendedFrame(s: mut string.StrHeap, vs: &stack.VmStack, fp: u64, saved: u32, live: &lumen.SuspendMap, arity: u32, regs: u32, len: u32): bool {
    var h := HeapOf(s)
    size := closure.CaptureListBytes(len)
    for i in 0..len -% FrameHeaderWords {
        keep := i < arity || i >= arity +% regs || live.KeepsReg(i -% arity)
        v := if keep { vs.ReadFrameCell(fp, stack.CellArgsBase +% u64(i)) } else { word.Undefined }
        off := closure.CaptureListBytes(i +% FrameHeaderWords)
        if h.LoadValue(saved, size, off) != v && !h.StoreValue(saved, size, off, v) {
            return false
        }
    }
    return true
}

// A completed iterator may still be referenced. Keep its brand, state
// and any pending requests, but release the entire execution context.
DiscardGenExecution(env: mut Env, t: &Temps) {
    for slot in [GenSlotCallee, GenSlotNewTarget, GenSlotThis, GenSlotResumeVal, GenSlotSavedRegs, GenSlotActiveFp] {
        _ = GenSlotSetRaw(env, t, 0, slot, word.Undefined)
    }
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
    if saved_len < FrameHeaderWords {
        _ = InternalIn(env)
        return none
    }
    argc_w := CaptureListAtIn(&*env, saved_idx, saved_len, FrameArgc)
    argc := Cast[u32](word.UnboxInt32(argc_w))
    arity_w := CaptureListAtIn(&*env, saved_idx, saved_len, FrameArity)
    arity := Trunc[u16](Cast[u32](word.UnboxInt32(arity_w)))
    regs_w := CaptureListAtIn(&*env, saved_idx, saved_len, FrameRegs)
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
    var i: u32 = FrameHeaderWords
    for i < s_len {
        env.vs.WriteFrameCell(fp, stack.CellArgsBase +% u64(i -% FrameHeaderWords), CaptureListAtIn(&*env, s_now, s_len, i))
        i = i +% 1
    }
    _ = GenSlotSetRaw(env, t, gen_slot, GenSlotActiveFp, BoxU64Num(fp))
    greg := GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, gen_slot)), GenSlotGenReg)
    if word.IsInt32(greg) && word.UnboxInt32(greg) < 0 {
        SetTlaEntry(env, fp, t.Load(&*env.vs, gen_slot))
    }
    return some(fp)
}
