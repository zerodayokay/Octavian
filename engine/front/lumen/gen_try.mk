// Why: try/catch/finally blocks must install innermost-first exception handlers and dispatch normal,
// throw, and abrupt completions cleanly.
//
// What: FnGen.TryStmt and try/catch/finally handler emission helpers.
//
// How: emits handler bodies after their guarded ranges starting with GetPending and dynenv
// restoration, and appends ExceptionHandler entries on close so inner ranges precede outer ones.

import prism
import spectrum.ops

// `try` with `catch`, `finally` or both (14.15.3).
FnGen.TryStmt(mut self, n: prism.AstNode): GenError!void {
    try self.ResetCompletion()
    ex := int(n.b)
    catch_n := self.br.extra[ex]
    fin_n := self.br.extra[ex + 1]
    if fin_n == 0 {
        try self.TryCatch(n.a, catch_n)
        return
    }
    try self.TryFinally(n.a, catch_n, fin_n)
}

// Saves `dynenv` for a handler, which restores it: an exception may leave scopes that pushed
// entries without passing their exits. NoReg when the body has no chain.
FnGen.SaveDynEnv(mut self): GenError!u32 {
    if self.lay.dynenv_reg == NoReg {
        return NoReg
    }
    s := try self.Temp()
    try self.Move(s, self.lay.dynenv_reg)
    return s
}

// A handler's first instructions: GetPending, then `dynenv` back to its value at the
// `try`.
FnGen.HandlerEntry(mut self, kind: u32, val: u32, dyn_save: u32): GenError!void {
    try self.E2(ops.Op.GetPending, OpReg(kind), OpReg(val))
    if dyn_save != NoReg {
        try self.Move(self.lay.dynenv_reg, dyn_save)
    }
}

// `try block catch (param) body` (14.15.3 TryStatement : try Block Catch): the catch clause in
// its own scope, its parameter bound from the exception.
FnGen.TryCatch(mut self, block: u32, catch_n: u32): GenError!void {
    dyn_save := try self.SaveDynEnv()
    start := try self.Label()
    end := try self.Label()
    after := try self.Label()
    try self.Bind(start)
    first := self.cb.InstrCount()
    try self.Stmt(block)
    try self.Bind(end)
    nonempty := self.cb.InstrCount() > first
    try self.Jump(after)
    h := try self.Label()
    try self.Bind(h)
    kind := try self.Temp()
    val := try self.Temp()
    try self.HandlerEntry(kind, val, dyn_save)
    // The catch clause's completion replaces the block's (14.15.3: C, then UpdateEmpty).
    try self.ResetCompletion()
    cn := self.br.nodes[int(catch_n)]
    parent := self.cur_scope
    sid := try self.OpenScope(prism.ScopeOpener(catch_n, false), prism.ScopeKind.Catch, parent)
    save := try self.InitScope(sid)
    if cn.a != 0 {
        try self.BindPattern(cn.a, val, BindMode.Init)
    }
    try self.Stmt(cn.b)
    try self.CloseScope(parent, save)
    self.Free(val)
    self.Free(kind)
    // A try block that emitted nothing cannot throw: its handler stays as dead code, so the
    // scopes of the catch clause are still walked in Prism's order.
    if nonempty {
        try self.cb.AddHandler(start, end, h, HandlerKind.Catch)
    }
    try self.Bind(after)
    if dyn_save != NoReg {
        self.Free(dyn_save)
    }
}

// `try ... finally` (14.15.3): the protected statement (with its catch, if any) leaves through
// the finally block on every path. Its completion is the pair (kind, val): a normal completion
// falls through SwitchCompletion; a throw comes from GetPending and is rethrown by it; a
// jump out is one of the `try`'s exit routes, whose stub sets its kind (CompletionJumpBase + i)
// and whose SwitchCompletion case continues the jump outward.
FnGen.TryFinally(mut self, block: u32, catch_n: u32, fin_n: u32): GenError!void {
    kind := try self.Temp()
    val := try self.Temp()
    dyn_save := try self.SaveDynEnv()
    entry := try self.Label()
    after := try self.Label()
    try self.OpenCtx(CtxKind.Finally, after, after, self.NoLabels(), kind, val)
    start := try self.Label()
    end := try self.Label()
    try self.Bind(start)
    first := self.cb.InstrCount()
    if catch_n != 0 {
        try self.TryCatch(block, catch_n)
    } else {
        try self.Stmt(block)
    }
    try self.Bind(end)
    nonempty := self.cb.InstrCount() > first
    c := self.ctx.Pop() else {
        fail GenInternal(pos: self.pos)
    }
    routes := try self.TakeRoutes(&c)
    try self.E2(ops.Op.LdInt, OpReg(kind), OpImm(CompletionNormal))
    if routes.Len() > 0 || nonempty {
        try self.Jump(entry)
    }
    for i in 0..routes.Len() {
        try self.Bind(routes[i].stub)
        try self.E2(ops.Op.LdInt, OpReg(kind), OpImm(CompletionJumpBase + Trunc[i32](i)))
        try self.Jump(entry)
    }
    if nonempty {
        h := try self.Label()
        try self.Bind(h)
        try self.HandlerEntry(kind, val, dyn_save)
        try self.cb.AddHandler(start, end, h, HandlerKind.Finally)
    }
    try self.Bind(entry)
    try self.FinallyBlock(fin_n)
    try self.EndFinally(kind, val, routes, after)
    try self.Bind(after)
    if dyn_save != NoReg {
        self.Free(dyn_save)
    }
    self.Free(val)
    self.Free(kind)
}

// The finally block. A script keeps the completion value it arrived with when the block
// completes normally (14.15.3: F is replaced by C), so the value is saved around it.
FnGen.FinallyBlock(mut self, fin_n: u32): GenError!void {
    c := self.lay.completion_reg
    if c == NoReg {
        try self.Stmt(fin_n)
        return
    }
    save := try self.Temp()
    try self.Move(save, c)
    // ECMA-262 14.15.3 UpdateEmpty applies to an abrupt finally as
    // well. Only a normally completed finally restores the try value.
    try self.E1(ops.Op.LdUndef, OpReg(c))
    try self.Stmt(fin_n)
    try self.Move(c, save)
    self.Free(save)
}

// SwitchCompletion at the end of a finally block: a normal completion falls through to
// `after`, the table's default too; route i's case is the label its interrupted jump, made again
// from outside the `try`, goes to (ExitTarget: a single forward label), so no continuation code
// stands between.
FnGen.EndFinally(mut self, kind: u32, val: u32, routes: []Route, after: LabelId): GenError!void {
    var cases := List[PendingSwitchCase].New(self.a)
    for i in 0..routes.Len() {
        target := try self.ExitTarget(routes[i].target, routes[i].cont)
        try cases.Push(PendingSwitchCase(is_str: false, int_key: CompletionJumpBase + Trunc[i32](i), str_atom: 0, target_label: target))
    }
    k := try self.cb.EmitSwitchTable(after, cases.Items())
    try self.E3(ops.Op.SwitchCompletion, OpReg(kind), OpReg(val), OpConst(k))
}
