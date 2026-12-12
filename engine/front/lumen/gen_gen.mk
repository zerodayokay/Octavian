// Why: generators and async generators must lower yield and yield* delegation with exact resume-mode
// dispatch and live-register bitmaps.
//
// What: ResumeNext, ResumeThrow, ResumeReturn, and FnGen generator suspend/yield/finish helpers.
//
// How: emits initial suspend and yield points with active temporary watermarks, routes resume
// completions through GenResumeMode, and finalizes R-bit liveness bitmaps after register allocation.

import prism
import spectrum.ops

/// Generator resume mode: normal `.next(value)` completion.
export const ResumeNext: i32 = 0
/// Generator resume mode: abrupt `.throw(value)` completion.
export const ResumeThrow: i32 = 1
/// Generator resume mode: abrupt `.return(value)` completion.
export const ResumeReturn: i32 = 2

// Recorded suspend instruction awaiting final bitmap emission once `cb.SetRegisters` has run.
struct PendingGenSuspend {
    instr_idx: u32
    // Number of local+temp registers [0, live_count) live at this suspend point (R-bit prefix).
    live_count: u32
}

// Whether `kind` is a generator or async generator function.
IsGeneratorKind(kind: prism.FunctionKind): bool {
    return match kind {
        .Generator | .GeneratorMethod | .AsyncGenerator | .AsyncGeneratorMethod { true }
        _ { false }
    }
}

// Whether `kind` is an async generator function (`async function*`).
IsAsyncGeneratorKind(kind: prism.FunctionKind): bool {
    return kind == prism.FunctionKind.AsyncGenerator || kind == prism.FunctionKind.AsyncGeneratorMethod
}

// Whether `kind` is an async function, async arrow, async method, or async generator.
IsAsyncFnKind(kind: prism.FunctionKind): bool {
    return match kind {
        .AsyncFunction | .AsyncArrow | .AsyncMethod | .AsyncGenerator | .AsyncGeneratorMethod { true }
        _ { false }
    }
}

// Emits a `Yield`, `YieldResult` or `Await` with the next sequential suspend-table row index and
// records its instruction index and active register watermark for FinishSuspends.
FnGen.EmitSuspend(mut self, op: ops.Op, dst: u32, src: u32): GenError!void {
    s_idx := Trunc[u32](self.suspend_instrs.Len())
    instr_idx := Trunc[u32](self.cb.InstrCount())
    try self.E3(op, OpReg(dst), OpReg(src), OpIndex(s_idx))
    // All locals [0, lay.locals) (including gen_reg, dynenv, cells, ret_reg, TDZ slots) plus all
    // currently allocated temporaries [lay.locals, lay.locals + temp_top) stay live across resume.
    live_count := self.lay.locals + self.temp_top
    try self.suspend_instrs.Push(PendingGenSuspend(instr_idx: instr_idx, live_count: live_count))
}

// Finalizes every recorded suspend point into `self.cb.suspends` AFTER `self.cb.SetRegisters` has
// set final `R = regs`, so every bitmap has exact width `R` bits.
FnGen.FinishSuspends(mut self): GenError!void {
    if self.suspend_instrs.Len() == 0 {
        return
    }
    var live := List[u16].New(self.a)
    for s in self.suspend_instrs.Items() {
        live.Clear()
        for r in 0..int(s.live_count) {
            try live.Push(Trunc[u16](r))
        }
        _ = try self.cb.AddSuspend(s.instr_idx, live.Items())
    }
}

// Emits the initial start suspension of a `Generator` or `AsyncGenerator` right after `GenStart`
// (ECMA-262 27.5.3.2 GeneratorStart / 27.6.3.2 AsyncGeneratorStart): suspends at row 0 and handles
// `.next()` (enter body), `.throw(e)` (throw into body/async handler), and `.return(v)` (complete).
FnGen.EmitGeneratorInitialSuspend(mut self): GenError!void {
    res := try self.Temp()
    try self.EmitSuspend(ops.Op.Yield, res, self.lay.gen_reg)
    try self.EmitResumeDispatch(res, IsAsyncGeneratorKind(self.br.kind))
    self.Free(res)
}

// Emits the mandatory `GenResumeMode` instruction immediately following `Yield` (LV11) and
// dispatches on `(mode, val)`:
//   - ResumeNext (0): moves `val` into `dst` and continues.
//   - ResumeThrow (1): `Throw val` (caught by enclosing try/catch/finally or async handler).
//   - ResumeReturn (2): unwinds active try/finally/using/for-of contexts and returns `val`.
FnGen.EmitResumeDispatch(mut self, dst: u32, is_async_gen: bool): GenError!void {
    mode := try self.Temp()
    rval := try self.Temp()
    try self.E2(ops.Op.GenResumeMode, OpReg(mode), OpReg(rval))
    not_next := try self.Label()
    after := try self.Label()
    k_reg := try self.Temp()

    try self.E2(ops.Op.LdInt, OpReg(k_reg), OpImm(ResumeNext))
    try self.S3(ops.Op.StrictEq, OpReg(k_reg), OpReg(mode), OpReg(k_reg))
    try self.CondJump(ops.Op.JmpFalse, k_reg, not_next)
    try self.Move(dst, rval)
    try self.Jump(after)

    try self.Bind(not_next)
    is_ret := try self.Label()
    try self.E2(ops.Op.LdInt, OpReg(k_reg), OpImm(ResumeThrow))
    try self.S3(ops.Op.StrictEq, OpReg(k_reg), OpReg(mode), OpReg(k_reg))
    try self.CondJump(ops.Op.JmpFalse, k_reg, is_ret)
    try self.E1(ops.Op.Throw, OpReg(rval))

    try self.Bind(is_ret)
    if is_async_gen {
        // ECMA-262 27.6.3.7 step 8.b: AsyncGeneratorYield awaits the abrupt return value.
        try self.EmitAwaitReg(rval, rval)
    }
    try self.ReturnFromReg(rval)

    try self.Bind(after)
    self.Free(k_reg)
    self.Free(rval)
    self.Free(mode)
}

// Returns the value currently in `val_reg`, unwinding active `finally`/`using`/`for-of`/`dynenv`
// contexts via `ret_reg` -> `ret_label` when any are open, or directly emitting Return/AsyncReturn.
FnGen.ReturnFromReg(mut self, val_reg: u32): GenError!void {
    is_async := IsAsyncFnKind(self.br.kind)
    if !self.HasUnwinding() {
        op := if is_async { ops.Op.AsyncReturn } else { ops.Op.Return }
        try self.E1(op, OpReg(val_reg))
        return
    }
    r := self.lay.ret_reg
    if r == NoReg {
        fail GenInternal(pos: self.pos)
    }
    try self.Move(r, val_reg)
    try self.JumpOut(-1, false)
}

// `yield`, `yield expr`, and `yield* expr` (ECMA-262 15.5.5).
FnGen.YieldExpr(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    if (n.flags & prism.NodeFlagGenerator) != 0 {
        return try self.EmitYieldStar(n, dst)
    }
    is_async_gen := IsAsyncGeneratorKind(self.br.kind)
    v := try self.Dest(dst)
    val := try self.Temp()
    if n.a != 0 {
        _ = try self.Expr(n.a, some(val))
    } else {
        try self.E1(ops.Op.LdUndef, OpReg(val))
    }
    if is_async_gen {
        // ECMA-262 27.6.3.7 AsyncGeneratorYield: await the yielded operand before yielding.
        try self.EmitAwaitReg(val, val)
    }
    try self.EmitSuspend(ops.Op.Yield, v.reg, val)
    self.Free(val)
    try self.EmitResumeDispatch(v.reg, is_async_gen)
    return v
}

// `yield* expr` delegation loop (ECMA-262 15.5.5 YieldExpression : yield * AssignmentExpression;
// 27.6.3.8 for AsyncGenerator). Expands strictly in bytecode with a single forward-dominated Loop
// back-edge (LV13) and GenResumeMode immediately following Yield (LV11).
FnGen.EmitYieldStar(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    is_async_gen := IsAsyncGeneratorKind(self.br.kind)
    res := try self.Dest(dst)

    // Evaluate iterable and open sync or async iterator record (3-register run: iter, next, done).
    iter_obj := try self.ExprTemp(n.a)
    rec := try self.Temp()
    next_fn := try self.Temp()
    _ = try self.Temp() // rec + 2 (done slot of iterator record)
    get_op := if is_async_gen { ops.Op.GetAsyncIterator } else { ops.Op.GetIterator }
    try self.S2(get_op, OpReg(rec), OpReg(iter_obj.reg))

    // Delegation loop state: current resume mode and sent value.
    mode := try self.Temp()
    sent := try self.Temp()
    inner := try self.Temp()
    flag := try self.Temp()
    fn_r := try self.Temp()
    arg_r := try self.Temp()

    try self.E2(ops.Op.LdInt, OpReg(mode), OpImm(ResumeNext))
    try self.E1(ops.Op.LdUndef, OpReg(sent))

    head := try self.Label()
    not_next := try self.Label()
    do_return := try self.Label()
    no_throw := try self.Label()
    no_return := try self.Label()
    check_res := try self.Label()
    do_yield := try self.Label()
    finish := try self.Label()

    try self.Bind(head)

    // Case 1: ResumeNext -> Call(iteratorRecord.[[NextMethod]], iteratorRecord.[[Iterator]], [sent]).
    try self.E2(ops.Op.LdInt, OpReg(flag), OpImm(ResumeNext))
    try self.S3(ops.Op.StrictEq, OpReg(flag), OpReg(mode), OpReg(flag))
    try self.CondJump(ops.Op.JmpFalse, flag, not_next)
    try self.Move(arg_r, sent)
    try self.S4(ops.Op.Call, OpReg(inner), OpReg(next_fn), OpReg(rec), OpRegRun(arg_r, 1))
    if is_async_gen {
        try self.EmitAwaitReg(inner, inner)
    }
    try self.Jump(check_res)

    // Case 2: ResumeThrow -> GetMethod(iterator, "throw").
    try self.Bind(not_next)
    try self.E2(ops.Op.LdInt, OpReg(flag), OpImm(ResumeThrow))
    try self.S3(ops.Op.StrictEq, OpReg(flag), OpReg(mode), OpReg(flag))
    try self.CondJump(ops.Op.JmpFalse, flag, do_return)
    try self.S3(ops.Op.GetNamed, OpReg(fn_r), OpReg(rec), try self.KnownAtomK(self.atoms.throw_atom, "throw"))
    try self.JumpIfNullish(fn_r, flag, no_throw)
    try self.Move(arg_r, sent)
    try self.S4(ops.Op.Call, OpReg(inner), OpReg(fn_r), OpReg(rec), OpRegRun(arg_r, 1))
    if is_async_gen {
        try self.EmitAwaitReg(inner, inner)
    }
    try self.Jump(check_res)

    // Missing `.throw`: close inner iterator (step 7.b.iii) and throw TypeError.
    try self.Bind(no_throw)
    if is_async_gen {
        try self.EmitAsyncIterClose(rec, false)
    } else {
        try self.E1(ops.Op.IterClose, OpReg(rec))
    }
    try self.E1(ops.Op.ThrowTypeError, OpIndex(MsgYieldStarNoThrow))

    // Case 3: ResumeReturn -> GetMethod(iterator, "return").
    try self.Bind(do_return)
    try self.S3(ops.Op.GetNamed, OpReg(fn_r), OpReg(rec), try self.KnownAtomK(self.atoms.return_atom, "return"))
    try self.JumpIfNullish(fn_r, flag, no_return)
    try self.Move(arg_r, sent)
    try self.S4(ops.Op.Call, OpReg(inner), OpReg(fn_r), OpReg(rec), OpRegRun(arg_r, 1))
    if is_async_gen {
        try self.EmitAwaitReg(inner, inner)
    }
    try self.E1(ops.Op.CheckIterResult, OpReg(inner))
    try self.S3(ops.Op.GetNamed, OpReg(flag), OpReg(inner), try self.KnownAtomK(self.atoms.done, "done"))
    try self.CondJump(ops.Op.JmpFalse, flag, do_yield)
    try self.S3(ops.Op.GetNamed, OpReg(arg_r), OpReg(inner), try self.KnownAtomK(self.atoms.value, "value"))
    try self.ReturnFromReg(arg_r)

    // Missing `.return`: complete with sent value (step 7.c.iv).
    try self.Bind(no_return)
    if is_async_gen {
        try self.EmitAwaitReg(sent, sent)
    }
    try self.ReturnFromReg(sent)

    // Check inner.done; if true, yield* evaluates to inner.value.
    try self.Bind(check_res)
    try self.E1(ops.Op.CheckIterResult, OpReg(inner))
    try self.S3(ops.Op.GetNamed, OpReg(flag), OpReg(inner), try self.KnownAtomK(self.atoms.done, "done"))
    try self.CondJump(ops.Op.JmpTrue, flag, finish)

    // AsyncGeneratorYield receives IteratorValue without another Await.
    // GeneratorYield forwards the object, leaving value access to its caller.
    try self.Bind(do_yield)
    if is_async_gen {
        try self.S3(ops.Op.GetNamed, OpReg(arg_r), OpReg(inner), try self.KnownAtomK(self.atoms.value, "value"))
        try self.EmitSuspend(ops.Op.Yield, sent, arg_r)
    } else {
        try self.EmitSuspend(ops.Op.YieldResult, sent, inner)
    }
    try self.E2(ops.Op.GenResumeMode, OpReg(mode), OpReg(sent))
    if is_async_gen {
        try self.UnwrapDelegateReturn(mode, sent, flag)
    }
    try self.LoopTo(head)

    // Delegation complete: result is inner.value.
    try self.Bind(finish)
    try self.S3(ops.Op.GetNamed, OpReg(res.reg), OpReg(inner), try self.KnownAtomK(self.atoms.value, "value"))

    self.FreeFrom(rec)
    self.Release(iter_obj)
    return res
}

// ECMA-262 AsyncGeneratorUnwrapYieldResumption (sec-asyncgeneratorunwrapyieldresumption)
// Await a return completion before looking up the delegate's method.
// A rejection resumes delegation as a throw, including its cleanup rules.
FnGen.UnwrapDelegateReturn(mut self, mode: u32, sent: u32, flag: u32): GenError!void {
    start := try self.Label()
    end := try self.Label()
    rejected := try self.Label()
    after := try self.Label()
    try self.E2(ops.Op.LdInt, OpReg(flag), OpImm(ResumeReturn))
    try self.S3(ops.Op.StrictEq, OpReg(flag), OpReg(mode), OpReg(flag))
    try self.CondJump(ops.Op.JmpFalse, flag, after)
    try self.Bind(start)
    try self.EmitAwaitReg(sent, sent)
    try self.Bind(end)
    try self.Jump(after)
    try self.Bind(rejected)
    try self.E2(ops.Op.GetPending, OpReg(flag), OpReg(sent))
    try self.E2(ops.Op.LdInt, OpReg(mode), OpImm(ResumeThrow))
    try self.cb.AddHandler(start, end, rejected, HandlerKind.Catch)
    try self.Bind(after)
}

// Jumps to `target` when `val_reg` is strictly `undefined` or strictly `null` (using `scratch`).
FnGen.JumpIfNullish(mut self, val_reg: u32, scratch: u32, target: LabelId): GenError!void {
    try self.E1(ops.Op.LdUndef, OpReg(scratch))
    try self.S3(ops.Op.StrictEq, OpReg(scratch), OpReg(val_reg), OpReg(scratch))
    try self.CondJump(ops.Op.JmpTrue, scratch, target)
    try self.E1(ops.Op.LdNull, OpReg(scratch))
    try self.S3(ops.Op.StrictEq, OpReg(scratch), OpReg(val_reg), OpReg(scratch))
    try self.CondJump(ops.Op.JmpTrue, scratch, target)
}

// Constant-pool Atom operand for a runtime-spelled property name (`"next"`, `"done"`, `"value"`,
// `"throw"`, `"return"`, `"default"`): uses the mapped atom when present in Prism's table, else
// `ImageNoAtom` alongside its exact WTF-8 bytes for cache/runtime interning.
FnGen.KnownAtomK(mut self, prism_atom: u32, text: str): GenError!Operand {
    id := self.map.ResolveKnown(prism_atom, text)
    return OpConst(try self.cb.consts.AddAtom(id, text))
}
