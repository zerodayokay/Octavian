// Why: Ray's frame loop runs without borrowing Env, so ops that need heap, object, or
// call access exit to the Env driver and resume once performed.
// What: SafepointIfDue, RayEntry.RunIn, RayEntry.RunInWithRaise, and PerformEnvExit.
// How: polls SafepointIfDue at loop entry, decodes the exited instruction at (fp, pc),
// executes the op on mut Env, and resumes Ray at the next offset or raises its throw.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.roots
import oct_heap.stack
import oct_heap.word

// The environment's side of Ray (env_exit.mk): RunIn runs frames through Ray's Step and performs, with `mut Env`, each
// op the loop leaves to it, then resumes Step at the next offset, or at the op's own offset raising its throw. Ray's
// fast arms are untouched: only an op whose fallback needs the environment pays the exit, a Step return and a decode
// of the one instruction (recorded as L2 debt in the engine specification).

/// Runs the collection safepoint if due before entering or resuming Ray's frame loop (` (2)`).
export SafepointIfDue(env: mut Env) {
    if SafepointDue(&*env) {
        Safepoint(env)
    }
}

/// Runs the frame its caller pushed at `base` from bytecode offset `pc` (PushFrame, then Prologue) through Ray's
/// entry, performing every op Ray leaves to the environment: the frame's value or a sentinel (CT9.1), the frame
/// popped (RY5). A call of a Ray-kind function from script pushes its frame and goes on in the same Step, so script
/// recursion costs no native stack.
export RayEntry.RunIn(&self, env: mut Env, base: u64, pc: u32): word.Value {
    return self.RunInWithRaise(env, base, pc, word.Undefined)
}

/// Like `RunIn`, optionally raising an initial exception sentinel (`word.Exc` / `word.Term`) at `pc` in `base`
/// before running instructions (used to resume a rejected `await` directly into enclosing `try`/`catch`/`finally`).
export RayEntry.RunInWithRaise(&self, env: mut Env, base: u64, pc: u32, initial_raise: word.Value): word.Value {
    if initial_raise != word.Undefined {
        return self.DriveFrames(env, base, base, pc, initial_raise)
    }
    return self.RunWithCache(env, base, pc, none)
}

RayEntry.RunWithCache(&self, env: mut Env, base: u64, pc: u32, cache: ?mut RayFrameCache): word.Value {
    if f := self.run_env {
        res_env := f(env, base, pc, cache)
        if res_env == word.Exc { MaterializePendingError(env) }
        return res_env
    }
    return self.DriveFrames(env, base, base, pc, word.Undefined)
}

/// Continue a reconstructed inline stack using the ordinary Ray return and exception paths.
export RayEntry.DriveFrames(&self, env: mut Env, base: u64, fp: u64, pc: u32, initial_raise: word.Value): word.Value {
    step := self.step
    var exit := EnvExit(fp: fp, pc: pc)
    var at := Resume(fp: fp, pc: pc, raise: initial_raise)
    for {
        // (2): the frame loop's one collection safepoint. The Cx nursery request is the first check.
        SafepointIfDue(env)
        var h := roots.Heap.NewRunning(mut *env.s.agent_cx, env.pk, &*env.code) else {
            return InternalIn(env)
        }
        res := step(self.frame, mut h, mut *env.vs, &*env.code, &env.interrupt_hooks, base, at.fp, at.pc, at.raise, mut exit)
        if res != sem.FallbackWord {
            if res == word.Exc {
                MaterializePendingError(env)
            }
            return res
        }
        at = Perform(env, exit.fp, exit.pc)
        if at.fp == SuspendReturnFp {
            if at.raise == word.Exc {
                MaterializePendingError(env)
            }
            return at.raise
        }
    }
}

// The runtime consumes only u32 fields, reinterpreting signed immediates
// with Trunc[i32]. Keep a copy while a nested call can evict this slot.
const ExitSlots: int = 128
// Grow once after four cachefuls of evictions. Small agents keep the
// 8 KiB table. A larger script can use at most 64 KiB of live entries.
const LargeExitSlots: int = 1024
const ExitEvictionLimit: u32 = Trunc[u32](ExitSlots * 4)

struct ExitOperand {
    val: u32
    count: u32
}

struct ExitInstr {
    op: ops.Op
    pc: u32
    operands: [5]ExitOperand
}

// Two records per set, one cache line each. Co-locate the strict bit
// with the opcode to keep all five value/count pairs in that line.
struct ExitRecord {
    address: uint
    op: ops.Op
    strict: bool
    // Only the first record needs this bit.
    second_recent: bool
    pc: u32
    next: u32
    k: u32
    operands: [5]ExitOperand
}

ExitRecord.Load(&self): Exited {
    return Exited(ins: ExitInstr(op: self.op, pc: self.pc, operands: self.operands), next: self.next, k: self.k, strict: self.strict)
}

// Don't let page-aligned image allocations all choose the same set at
// PC zero. The high half of this Fibonacci hash mixes both coordinates.
ExitSet(address: uint, pc: u32, slots: int): int {
    hash := (u64(address) +% u64(pc)) *% 0x9E37_79B9_7F4A_7C15
    return Cast[int](Trunc[u32](hash >> 32) & Trunc[u32](slots / 2 - 1)) * 2
}

LookupExit(records: mut []ExitRecord, slot: int, address: uint, pc: u32): ?Exited {
    if records[slot].address == address && records[slot].pc == pc {
        records[slot].second_recent = false
        return some(records[slot].Load())
    }
    if records[slot + 1].address == address && records[slot + 1].pc == pc {
        records[slot].second_recent = true
        return some(records[slot + 1].Load())
    }
    return none
}

RememberExit(records: mut []ExitRecord, slot: int, address: uint, x: &Exited) {
    use_second := records[slot].address != 0 && (records[slot + 1].address == 0 || !records[slot].second_recent)
    records[slot].second_recent = use_second
    victim := if use_second { slot + 1 } else { slot }
    records[victim] = ExitRecord(address: address, op: x.ins.op, strict: x.strict, second_recent: false,
        pc: x.ins.pc, next: x.next, k: x.k, operands: x.ins.operands)
}

// With a longer power-of-two mask, each entry either stays put or
// moves entirely outside the old range. Keep the way within its new
// set, so a pair that stays together also keeps its recency bit.
GrowExitCache(jobs: mut JobQueue) {
    jobs.exit_evictions = 0
    jobs.exits.Resize(LargeExitSlots, EmptyExitRecord) else { return }
    records := jobs.exits.ItemsMut()
    for i in 0..ExitSlots {
        record := records[i]
        if record.address == 0 { continue }
        dest := ExitSet(record.address, record.pc, LargeExitSlots)
        if dest >= ExitSlots {
            records[dest + (i & 1)] = record
            records[i] = EmptyExitRecord
        }
    }
}

PackExit(ins: &lumen.DecodedInstr): ExitInstr {
    var args: [5]ExitOperand = [ExitOperand(val: 0, count: 0); 5]
    for i in 0..Cast[int](ins.operand_count) {
        args[i] = ExitOperand(val: Trunc[u32](ins.operands[i].val), count: ins.operands[i].count)
    }
    return ExitInstr(op: ins.op, pc: ins.pc, operands: args)
}

/// What an op Ray left needs from its frame's image, read while the image is borrowed and before the environment is:
/// the instruction, the offset after it, the `a` field of its constant operand (an atom, or a Function constant's
/// function index; NoAtom without one), and whether the frame's code is strict.
struct Exited {
    ins: ExitInstr
    next: u32
    k: u32
    strict: bool
}

// Decodes the instruction at `pc` of the frame at `fp`; none when the frame names no verified code or `pc` holds no
// instruction, which only a corrupt frame gives (G1).
Decode(env: mut Env, fp: u64, pc: u32): ?Exited {
    img := FrameImage(&*env.code, &*env.vs, fp) else {
        return none
    }
    // A function image is immutable. Retirement clears Verified above and
    // never recycles the address during this agent's lifetime.
    address := img.Ref().Addr()
    slots := env.jobs.exits.Len()
    var slot := ExitSet(address, pc, if slots == 0 { ExitSlots } else { slots })
    if slots != 0 {
        if hit := LookupExit(env.jobs.exits.ItemsMut(), slot, address, pc) {
            return some(hit)
        }
    }
    x := DecodeExited(img.Bytes(), pc) else { return none }
    if slots == 0 {
        env.jobs.exits.Resize(ExitSlots, EmptyExitRecord) else { return some(x) }
    } else if slots == ExitSlots && env.jobs.exits.Items()[slot].address != 0 && env.jobs.exits.Items()[slot + 1].address != 0 {
        env.jobs.exit_evictions = env.jobs.exit_evictions +% 1
        if env.jobs.exit_evictions == ExitEvictionLimit {
            GrowExitCache(mut *env.jobs)
            slot = ExitSet(address, pc, env.jobs.exits.Len())
        }
    }
    RememberExit(env.jobs.exits.ItemsMut(), slot, address, &x)
    return some(x)
}

const EmptyExitRecord: ExitRecord = ExitRecord(address: 0, op: ops.Op.Nop, strict: false, second_recent: false,
    pc: 0, next: 0, k: NoAtom, operands: [ExitOperand(val: 0, count: 0); 5])

DecodeExited(bytes: []u8, pc: u32): ?Exited {
    ins := lumen.DecodeInstruction(CodeOf(bytes), pc) else {
        return none
    }
    info := lumen.ImageFunction(bytes) else {
        return none
    }
    var k := NoAtom
    for i in 0..Cast[int](ins.operand_count) {
        if ins.operands[i].kind == sem.OperandKind.Const {
            if ins.op == ops.Op.CreateSharedStruct {
                k = Trunc[u32](ins.operands[i].val)
            } else {
                tag := if ins.op == ops.Op.CreateClosure { lumen.ConstTag.Function } else { lumen.ConstTag.Atom }
                k = ConstField(RayRt.Consts(bytes), Trunc[u32](ins.operands[i].val), tag)
            }
        }
    }
    return some(Exited(ins: PackExit(&ins), next: pc +% ins.len, k: k, strict: info.strict))
}

/// Register operand `i` of `x`'s instruction.
Reg(x: &Exited, i: int): u32 {
    return Trunc[u32](x.ins.operands[i].val)
}

/// The value of register operand `i` of `x`'s instruction in the frame at `fp`.
In(env: &Env, fp: u64, x: &Exited, i: int): word.Value {
    return env.vs.ReadReg(fp, Reg(x, i))
}

/// Performs the op at `pc` of the frame at `fp`, which Ray left to the environment, and returns where Ray goes on.
export PerformEnvExit(env: mut Env, fp: u64, pc: u32): Resume {
    return Perform(env, fp, pc)
}

// Performs the op at `pc` of the frame at `fp`, which Ray left to the environment, and says where Ray goes on.
Perform(env: mut Env, fp: u64, pc: u32): Resume {
    x := Decode(env, fp, pc) else {
        return Resume(fp: fp, pc: pc, raise: InternalIn(env))
    }
    return PerformDecoded(env, fp, pc, &x)
}

PerformDecoded(env: mut Env, fp: u64, pc: u32, x: &Exited): Resume {
    match x.ins.op {
        ops.Op.Call { return CallAt(env, fp, pc, x, In(&*env, fp, x, 2), 3, false) }
        ops.Op.CallUndefThis { return CallAt(env, fp, pc, x, word.Undefined, 2, false) }
        ops.Op.CallSpread { return CallSpreadAt(env, fp, pc, x, false) }
        ops.Op.CallEval { return CallEvalAt(env, fp, pc, x, false) }
        ops.Op.CallEvalSpread { return CallEvalAt(env, fp, pc, x, true) }
        ops.Op.New { return CallAt(env, fp, pc, x, In(&*env, fp, x, 2), 3, true) }
        ops.Op.NewSpread { return CallSpreadAt(env, fp, pc, x, true) }
        ops.Op.SuperCall { return SuperCallAt(env, fp, pc, x, false) }
        ops.Op.SuperCallSpread { return SuperCallAt(env, fp, pc, x, true) }
        ops.Op.AddDisposable { return AddDisposableAt(env, fp, x) }
        ops.Op.DisposeResources { return DisposeResourcesAt(env, fp, x) }
        ops.Op.ModuleBody { return ModuleBodyAt(env, fp, x) }
        ops.Op.GenStart { return GenStartAt(env, fp, x) }
        ops.Op.Yield { return YieldAt(env, fp, x, false) }
        ops.Op.YieldResult { return YieldAt(env, fp, x, true) }
        ops.Op.Await { return AwaitAt(env, fp, x) }
        ops.Op.GenResumeMode { return GenResumeModeAt(env, fp, x) }
        ops.Op.AsyncReturn { return AsyncReturnAt(env, fp, x) }
        ops.Op.AsyncThrow { return AsyncThrowAt(env, fp, x) }
        ops.Op.WithBaseObject { return WithBaseObjectAt(env, fp, x) }
        ops.Op.GetIterator { return GetIteratorAt(env, fp, x) }
        ops.Op.GetAsyncIterator { return GetAsyncIteratorAt(env, fp, x) }
        ops.Op.IterNext { return IterNextAt(env, fp, x) }
        ops.Op.IterClose { return IterCloseAt(env, fp, x, false) }
        ops.Op.IterCloseQuiet { return IterCloseAt(env, fp, x, true) }
        ops.Op.JmpTrue { return JumpAt(fp, x, ToBoolean(env, In(&*env, fp, x, 0)), word.True) }
        ops.Op.JmpFalse { return JumpAt(fp, x, ToBoolean(env, In(&*env, fp, x, 0)), word.False) }
        ops.Op.JmpNullish { return JumpAt(fp, x, Nullish(In(&*env, fp, x, 0)), word.True) }
        ops.Op.JmpUndef { return JumpAt(fp, x, Undefinedness(In(&*env, fp, x, 0)), word.True) }
        ops.Op.GetPending { return GetPendingAt(env, fp, x) }
        ops.Op.ForInNext { return ForInNextAt(env, fp, x) }
        ops.Op.SwitchStr { return SwitchStrAt(env, fp, x) }
        // C4-ray-polls-hints: a Loop arm's poll exit (budget.mk).
        ops.Op.Loop { return LoopPollAt(fp, x) }
        _ {}
    }
    v := PerformValue(env, fp, x)
    if word.IsSentinel(v) {
        return Resume(fp: fp, pc: pc, raise: v)
    }
    if HasDest(x.ins.op) {
        env.vs.WriteReg(fp, Reg(x, 0), v)
    }
    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
}

// True for an op whose operand 0 is the register it writes (derived from single-source `ops.OpSpecs`).
HasDest(op: ops.Op): bool {
    return ops.OpHasDest(op)
}

// The ops the environment performs whose result is one value word (written to operand 0 when HasDest) or a sentinel,
// each through the runtime's own path. Any other
// op is an internal error: its fallback asked for the environment, which has no path for it at L1.
PerformValue(env: mut Env, fp: u64, x: &Exited): word.Value {
    return match x.ins.op {
        ops.Op.LdConst { LoadConstAt(env, fp, Trunc[u32](x.ins.operands[1].val)) }
        ops.Op.GetGlobal { GenericGetGlobal(env, x.k) }
        ops.Op.SetGlobal { GenericSetGlobal(env, x.k, In(&*env, fp, x, 1), x.strict) }
        ops.Op.DeleteGlobal { GenericDeleteGlobal(env, x.k) }
        ops.Op.DeclareGlobals { DeclareGlobalsAt(env, fp, x) }
        ops.Op.PushWith { PushWithAt(env, fp, x) }
        ops.Op.PushEvalScope { PushEvalScopeAt(env, fp, x) }
        ops.Op.PushStaticScope { PushStaticScopeAt(env, fp, x) }
        ops.Op.LdName | ops.Op.StName | ops.Op.TypeOfName | ops.Op.DeleteName |
            ops.Op.ResolveName | ops.Op.LdResolvedName | ops.Op.StResolvedName | ops.Op.InitEvalFunction { DynamicNameAt(env, fp, x) }
        ops.Op.SetProtoLiteral { SetProtoLiteralIn(env, In(&*env, fp, x, 0), In(&*env, fp, x, 1)) }
        ops.Op.GetNamed { GenericGetNamed(env, In(&*env, fp, x, 1), x.k) }
        ops.Op.GetNamedOpt { GetNamedOptIn(env, In(&*env, fp, x, 1), x.k) }
        ops.Op.SetNamed { GenericSetNamed(env, In(&*env, fp, x, 0), x.k, In(&*env, fp, x, 2), x.strict) }
        ops.Op.DefineNamed {
            fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
            if RayEnvOps.FastDefineNamedHit(env, fn_idx, x.ins.pc, In(&*env, fp, x, 0), In(&*env, fp, x, 2)) {
                word.Undefined
            } else {
                RayEnvOps.MissDefineNamedAtom(env, fp, fn_idx, x.ins.pc, x.k, Reg(x, 0), Reg(x, 2))
            }
        }
        ops.Op.DeleteNamed { GenericDeleteNamed(env, In(&*env, fp, x, 1), x.k, x.strict) }
        ops.Op.GetKeyed { GenericGetKeyed(env, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.SetKeyed { GenericSetKeyed(env, In(&*env, fp, x, 0), In(&*env, fp, x, 1), In(&*env, fp, x, 2), x.strict) }
        ops.Op.DefineKeyed { GenericDefineKeyed(env, In(&*env, fp, x, 0), In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.DeleteKeyed { GenericDeleteKeyed(env, In(&*env, fp, x, 1), In(&*env, fp, x, 2), x.strict) }
        ops.Op.HasKeyed { GenericHasKeyed(env, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.In { GenericHasKeyed(env, In(&*env, fp, x, 2), In(&*env, fp, x, 1)) }
        ops.Op.InstanceOf { InstanceofOperator(env, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.DefineMethod | ops.Op.DefineGetter | ops.Op.DefineSetter { DefineMethodAt(env, fp, x) }
        ops.Op.NewObject { NewObjectIn(env) }
        ops.Op.NewArray { NewArrayAt(env, fp, x) }
        ops.Op.NewRegExp { NewRegExpAt(env, fp, Trunc[u32](x.ins.operands[1].val)) }
        ops.Op.GetTemplateObject { GetTemplateObjectAt(env, fp, Trunc[u32](x.ins.operands[1].val)) }
        ops.Op.SpreadInto { SpreadIntoAt(env, fp, Reg(x, 0), Reg(x, 1)) }
        ops.Op.CopyDataProps { CopyDataPropsAt(env, fp, x) }
        ops.Op.CreateClass { CreateClassAt(env, fp, x) }
        ops.Op.LdSuperBase { SuperBaseObject(env, fp) }
        ops.Op.LdSuperConstructor { SuperConstructor(env, fp) }
        ops.Op.GetSuper { SuperPropertyAt(env, fp, x, false, false) }
        ops.Op.SetSuper { SuperPropertyAt(env, fp, x, false, true) }
        ops.Op.GetSuperKeyed { SuperPropertyAt(env, fp, x, true, false) }
        ops.Op.SetSuperKeyed { SuperPropertyAt(env, fp, x, true, true) }
        ops.Op.NewPrivateName { NewPrivateNameAt(env, x.k) }
        ops.Op.DefinePrivate { DefinePrivateAt(env, fp, x) }
        ops.Op.GetPrivate { GetPrivateAt(env, fp, x) }
        ops.Op.SetPrivate { SetPrivateAt(env, fp, x) }
        ops.Op.HasPrivate { HasPrivateAt(env, fp, x) }
        ops.Op.CreateClosure { CreateClosureAt(env, fp, Reg(x, 0), x.k) }
        ops.Op.CoerceThis { CoerceThisAt(env, fp) }
        ops.Op.StrictEq { IsStrictlyEqual(env, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) }
        ops.Op.StrictNe { Not(IsStrictlyEqual(env, In(&*env, fp, x, 1), In(&*env, fp, x, 2))) }
        ops.Op.IsUndefOrNull { IsUndefOrNullIn(&*env, In(&*env, fp, x, 1)) }
        ops.Op.Not { Not(ToBoolean(env, In(&*env, fp, x, 1))) }
        ops.Op.ToObject { ToObject(env, In(&*env, fp, x, 1)) }
        ops.Op.TypeOf { TypeOfIn(env, In(&*env, fp, x, 1)) }
        ops.Op.TypeOfGlobal { TypeOfGlobalIn(env, x.k) }
        ops.Op.SetFunctionName { SetFunctionNameIn(env, In(&*env, fp, x, 0), In(&*env, fp, x, 1), Trunc[i32](x.ins.operands[2].val)) }
        ops.Op.NewCell { NewCellIn(env, fp, Reg(x, 1)) }
        ops.Op.LdLocalCell { LoadCellIn(env, In(&*env, fp, x, 1), false) }
        ops.Op.LdLocalCellChecked { LoadCellIn(env, In(&*env, fp, x, 1), true) }
        ops.Op.StLocalCell { StoreCellIn(env, In(&*env, fp, x, 0), In(&*env, fp, x, 1), false) }
        ops.Op.StLocalCellChecked { StoreCellIn(env, In(&*env, fp, x, 0), In(&*env, fp, x, 1), true) }
        ops.Op.LdCapture { LdCaptureAt(env, fp, Reg(x, 1)) }
        ops.Op.LdCell { LoadCellIn(env, LdCaptureAt(env, fp, Reg(x, 1)), false) }
        ops.Op.LdCellChecked { LoadCellOrImportAt(env, fp, x) }
        ops.Op.StCell { StoreCellIn(env, LdCaptureAt(env, fp, Reg(x, 0)), In(&*env, fp, x, 1), false) }
        ops.Op.StCellChecked { StoreCellIn(env, LdCaptureAt(env, fp, Reg(x, 0)), In(&*env, fp, x, 1), true) }
        ops.Op.CheckTdz { CheckTdzIn(env, In(&*env, fp, x, 0), x.k) }
        ops.Op.InitGlobalLexical { InitGlobalLexicalIn(env, x.k, In(&*env, fp, x, 1)) }
        ops.Op.ForInPrepare { ForInPrepareAt(env, fp, x) }
        ops.Op.CheckIterResult { CheckIteratorResult(env, In(&*env, fp, x, 0)) }
        ops.Op.CreateArgs { CreateArgsAt(env, fp, x) }
        ops.Op.CreateRest { CreateRestAt(env, fp, Reg(x, 0), Trunc[i32](x.ins.operands[1].val)) }
        ops.Op.BindThis { BindThisIn(env, In(&*env, fp, x, 0), In(&*env, fp, x, 1)) }
        ops.Op.ThrowConstAssign { ThrowMessageIn(env, ErrorKind.TypeError, Trunc[u32](x.ins.operands[0].val)) }
        ops.Op.ThrowTypeError { ThrowMessageIn(env, ErrorKind.TypeError, Trunc[u32](x.ins.operands[0].val)) }
        ops.Op.ThrowReferenceError { ThrowMessageIn(env, ErrorKind.ReferenceError, Trunc[u32](x.ins.operands[0].val)) }
        ops.Op.NewArrayFromRun { ArrayFromRunAt(env, fp, Reg(x, 0), Reg(x, 1), x.ins.operands[1].count) }
        ops.Op.CreateSharedStruct { CreateSharedStructFromFrame(env, fp, x.k) }
        ops.Op.NewSharedStruct { NewSharedStructAt(env, fp, x) }
        ops.Op.LdModuleVar { LdModuleVarAt(env, fp, x) }
        ops.Op.StModuleVar { StModuleVarAt(env, fp, x) }
        ops.Op.ImportMeta { ImportMetaAt(env, fp) }
        ops.Op.DynamicImport { PerformDynamicImportAt(env, fp, In(&*env, fp, x, 1), In(&*env, fp, x, 2), Trunc[u32](x.ins.operands[3].val)) }
        _ { OperatorAt(env, fp, x) }
    }
}

// Reads a capture cell or, for an isolated function's `ImportCell` capture, loads through the agent-private
// import-cell table (the engine specification 4, `A10`).
LoadCellOrImportAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    cap_idx := Reg(x, 1)
    if img := FrameImage(&*env.code, &*env.vs, fp) {
        bytes := img.Bytes()
        if ic := lumen.ImageImportCell(bytes, Cast[int](cap_idx)) {
            return LoadImportCell(env, ic.module_id, ic.export_index, ic.name_atom)
        }
    }
    return LoadCellIn(env, LdCaptureAt(env, fp, cap_idx), true)
}

// A conditional jump (JmpTrue, JmpFalse, JmpNullish, JmpUndef; 03 2.3) whose cases did not decide: its condition
// `c`, a Boolean or a sentinel, is compared with `jump_on`; it goes on at the target (operand 1, relative to the
// instruction's start, 03 2.2) or after the instruction. ToBoolean of a String reads its cell (ECMA-262 7.1.2 step 3).
JumpAt(fp: u64, x: &Exited, c: word.Value, jump_on: word.Value): Resume {
    if word.IsSentinel(c) {
        return Resume(fp: fp, pc: x.ins.pc, raise: c)
    }
    if c == jump_on {
        return Resume(fp: fp, pc: x.ins.pc +% Trunc[u32](x.ins.operands[1].val), raise: word.Undefined)
    }
    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
}

// True when `v` is undefined or null (JmpNullish's condition), as a Boolean.
Nullish(v: word.Value): word.Value {
    return if v == word.Undefined || v == word.Null { word.True } else { word.False }
}

// True when `v` is undefined (JmpUndef's condition), as a Boolean.
Undefinedness(v: word.Value): word.Value {
    return if v == word.Undefined { word.True } else { word.False }
}

// ECMA-262 14.15.3 (TryStatement) Catch and Finally entry, 03 2.5 step 2 and LB3: the handler's first instruction,
// `GetPending kind, val`, moves the pending exception from `cx.pending` into `val`, sets `kind` to a throw completion
// (oct_front.lumen's CompletionThrow) and clears `cx.pending`.
GetPendingAt(env: mut Env, fp: u64, x: &Exited): Resume {
    MaterializePendingError(env)
    c := mut *env.s.agent_cx
    env.vs.WriteReg(fp, Reg(x, 1), c.pending)
    env.vs.WriteReg(fp, Reg(x, 0), word.BoxInt32(lumen.CompletionThrow))
    c.pending = word.Undefined
    return Resume(fp: fp, pc: x.next, raise: word.Undefined)
}

// ECMA-262 B.3.1 `{ __proto__: v }`: sets [[Prototype]] only when `v` is an Object or `null`.
SetProtoLiteralIn(env: mut Env, o: word.Value, v: word.Value): word.Value {
    if !word.IsObject(o) {
        return InternalIn(env)
    }
    if word.IsObject(v) || word.IsNull(v) {
        r := SetPrototypeOf(env, word.RefIndex(o), v)
        if word.IsSentinel(r) {
            return r
        }
    }
    return word.Undefined
}

// Optional chaining `o?.k`: returns undefined for undefined/null, else `GenericGetNamed`.
GetNamedOptIn(env: mut Env, o: word.Value, atom: u32): word.Value {
    if word.IsUndefinedOrNull(o) {
        return word.Undefined
    }
    return GenericGetNamed(env, o, atom)
}

// `x == null` / `x == undefined` including Annex B `[[IsHTMLDDA]]`.
IsUndefOrNullIn(env: &Env, v: word.Value): word.Value {
    return word.BoxBool(word.IsUndefinedOrNull(v) || IsHtmlDdaObj(env, v))
}
