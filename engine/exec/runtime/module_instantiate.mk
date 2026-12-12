// Why: a cyclic dependency can call an exported function before the
// exporting module has executed a single statement.
// What: split declaration instantiation from module body execution.
// How: a verified boundary ends the hoist prefix. The module record
// keeps the next pc and any dynamic environment across the phase change.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.barrier
import oct_heap.stack
import oct_heap.word
import oct_object.closure

struct ModuleEntryPoint {
    record: u64
    pc: u32
    env_reg: u32
}

const EmptyModuleEntry: ModuleEntryPoint = ModuleEntryPoint(record: 0, pc: 0, env_reg: 0)

ModuleEntry(env: &Env, fn_index: u32): ModuleEntryPoint {
    handle := env.jobs.CachedModRecPin(fn_index) else { return EmptyModuleEntry }
    pc := RecordValue(env, handle, ModSlotBodyPc)
    if word.IsUndefined(pc) {
        return EmptyModuleEntry
    }
    reg := RecordValue(env, handle, ModSlotEnvReg)
    return ModuleEntryPoint(record: handle, pc: Trunc[u32](UnboxU64Num(pc)),
        env_reg: if word.IsUndefined(reg) { u32(0) } else { Trunc[u32](UnboxU64Num(reg)) })
}

StoreModuleState(env: mut Env, handle: u64, slot: u32, val: word.Value): bool {
    record := ReadPinnedFromQueue(&*env.jobs, handle)
    return word.IsObject(record) && barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx,
        mut *env.s.agent_cx, word.RefIndex(record), closure.CaptureListBytes(ModRecLen), closure.CaptureListBytes(slot), val)
}

FirstModuleOp(env: &Env, fn_index: u32): ?lumen.DecodedInstr {
    img := env.code.States().Verified(fn_index) else { return none }
    first := lumen.DecodeInstruction(CodeOf(img.Bytes()), 0) else { return none }
    return some(first)
}

InstantiateModule(env: mut Env, node: LinkNode): word.Value {
    first := FirstModuleOp(&*env, node.root) else { return InternalIn(env) }
    // Most modules have no declarations requiring a frame.
    if first.op == ops.Op.ModuleBody {
        if !StoreModuleState(env, node.record, ModSlotBodyPc, BoxU64Num(u64(first.len))) {
            return InternalIn(env)
        }
        return word.Undefined
    }
    _ = RunScriptFrame(env, node.root, true, true) else err {
        return ModuleLoadFailure(env, err)
    }
    if word.IsUndefined(RecordValue(&*env, node.record, ModSlotBodyPc)) {
        return InternalIn(env)
    }
    return word.Undefined
}

ModuleBodyAt(env: mut Env, fp: u64, x: &Exited): Resume {
    fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
    pin := env.jobs.CachedModRecPin(fn_idx) else {
        return Resume(fp: fp, pc: x.ins.pc, raise: InternalIn(env))
    }
    reg := Reg(x, 0)
    if !StoreModuleState(env, pin, ModSlotBodyPc, BoxU64Num(u64(x.next))) ||
        !StoreModuleState(env, pin, ModSlotEnvReg, BoxU64Num(u64(reg))) ||
        !StoreModuleState(env, pin, ModSlotEnv, env.vs.ReadReg(fp, reg)) {
        return Resume(fp: fp, pc: x.ins.pc, raise: InternalIn(env))
    }
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, fp)
    return Resume(fp: SuspendReturnFp, pc: 0, raise: word.Undefined)
}
