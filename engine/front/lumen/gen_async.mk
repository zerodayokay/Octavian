// Why: async functions, async arrows, async methods, and async generators must wrap execution in an
// outer promise-rejection boundary.
//
// What: FnGen async helpers (BeginAsyncBody, EndAsyncBody, AwaitExpr, ForAwaitLoop, AsyncDispose) and
// AsyncTryFrame.
//
// How: records an outer exception range starting right after GenStart that catches any uncaught throw,
// binds the pending exception via GetPending, and rejects via AsyncThrow.

import prism
import spectrum.ops

// Outer exception-handler frame wrapping an async function or async generator body so any
// uncaught exception rejects the returned promise / async generator request via `AsyncThrow`.
struct AsyncTryFrame {
    start: LabelId
}

// Opens the outer async exception boundary right after `GenStart` (before parameter evaluation for
// async functions/arrows/methods per ECMA-262 27.7.5.1, or before initial suspend for async
// generators per ECMA-262 27.6.3.2).
FnGen.BeginAsyncBody(mut self): GenError!AsyncTryFrame {
    start := try self.Label()
    try self.Bind(start)
    return AsyncTryFrame(start: start)
}

// Closes the outer async exception boundary after the epilogue, emitting the outer `GetPending` +
// `AsyncThrow` handler last so it nests cleanly outside every inner `try`/`finally`/`using` (LV10).
FnGen.EndAsyncBody(mut self, frame: AsyncTryFrame): GenError!void {
    end := try self.Label()
    try self.Bind(end)
    h := try self.Label()
    try self.Bind(h)
    kind := try self.Temp()
    val := try self.Temp()
    try self.E2(ops.Op.GetPending, OpReg(kind), OpReg(val))
    try self.E1(ops.Op.AsyncThrow, OpReg(val))
    self.Free(val)
    self.Free(kind)
    try self.cb.AddHandler(frame.start, end, h, HandlerKind.Catch)
}

// `await expr` (ECMA-262 27.7.5.3 Await, also used for top-level `await` in ES modules).
FnGen.AwaitExpr(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    v := try self.Dest(dst)
    val := try self.Temp()
    _ = try self.Expr(n.a, some(val))
    try self.EmitSuspend(ops.Op.Await, v.reg, val)
    self.Free(val)
    return v
}

// Awaits the value in `src_reg` and stores the resolved value into `dst_reg`.
FnGen.EmitAwaitReg(mut self, dst_reg: u32, src_reg: u32): GenError!void {
    try self.EmitSuspend(ops.Op.Await, dst_reg, src_reg)
}

// AsyncIteratorClose(iteratorRecord, completion) (ECMA-262 7.4.9): looks up `iterator.return`,
// calls it with `this = iterator` if present and not nullish, and `Await`s the returned promise.
// When `quiet` is true (abrupt throw unwind), any secondary exception raised by closing is caught
// and suppressed so the original exception remains pending.
FnGen.EmitAsyncIterClose(mut self, rec: u32, quiet: bool): GenError!void {
    if quiet {
        dyn_save := try self.SaveDynEnv()
        c_start := try self.Label()
        c_end := try self.Label()
        c_after := try self.Label()
        try self.Bind(c_start)
        first := self.cb.InstrCount()
        try self.EmitAsyncIterCloseCore(rec)
        try self.Bind(c_end)
        nonempty := self.cb.InstrCount() > first
        try self.Jump(c_after)
        if nonempty {
            h := try self.Label()
            try self.Bind(h)
            kind := try self.Temp()
            val := try self.Temp()
            try self.HandlerEntry(kind, val, dyn_save)
            self.Free(val)
            self.Free(kind)
            try self.cb.AddHandler(c_start, c_end, h, HandlerKind.Catch)
        }
        try self.Bind(c_after)
        if dyn_save != NoReg {
            self.Free(dyn_save)
        }
        return
    }
    try self.EmitAsyncIterCloseCore(rec)
}

// Core AsyncIteratorClose steps: `fn = rec.return; if (fn != null) { res = fn.call(rec); await res; }`.
FnGen.EmitAsyncIterCloseCore(mut self, rec: u32): GenError!void {
    fn_r := try self.Temp()
    scratch := try self.Temp()
    done_close := try self.Label()
    try self.S3(ops.Op.GetNamed, OpReg(fn_r), OpReg(rec), try self.KnownAtomK(self.atoms.return_atom, "return"))
    try self.JumpIfNullish(fn_r, scratch, done_close)
    try self.S4(ops.Op.Call, OpReg(scratch), OpReg(fn_r), OpReg(rec), OpRegRun(self.temp_base + self.temp_top, 0))
    try self.EmitAwaitReg(scratch, scratch)
    try self.E1(ops.Op.CheckIterResult, OpReg(scratch))
    try self.Bind(done_close)
    self.Free(scratch)
    self.Free(fn_r)
}
