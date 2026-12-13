// Why: ECMAScript loops and switch statements require structured control flow whose only backward
// edges are Loop instructions.
//
// What: FnGen loop (while, do-while, for, for-in, for-of) and switch emission methods.
//
// How: routes continue targets and iteration ends forward to a single Loop instruction at the loop
// tail, handles per-iteration lexical bindings for for-loops, and manages iterator closing on abrupt
// exits.

import prism
import spectrum.ops

// `while (test) body` (14.7.3.2).
FnGen.WhileStmt(mut self, n: prism.AstNode): GenError!void {
    labels := self.TakeLabels()
    try self.ResetCompletion()
    head := try self.Label()
    exit := try self.Label()
    cont := try self.Label()
    try self.OpenCtx(CtxKind.Loop, exit, cont, labels, NoReg, NoReg)
    try self.Bind(head)
    try self.JumpIf(n.a, exit, false)
    try self.Stmt(n.b)
    try self.Bind(cont)
    try self.LoopTo(head)
    self.PopCtx()
    try self.Bind(exit)
}

// `do body while (test)` (14.7.2.2).
FnGen.DoWhileStmt(mut self, n: prism.AstNode): GenError!void {
    labels := self.TakeLabels()
    try self.ResetCompletion()
    head := try self.Label()
    exit := try self.Label()
    cont := try self.Label()
    try self.OpenCtx(CtxKind.Loop, exit, cont, labels, NoReg, NoReg)
    try self.Bind(head)
    try self.Stmt(n.a)
    try self.Bind(cont)
    try self.JumpIf(n.b, exit, false)
    try self.LoopTo(head)
    self.PopCtx()
    try self.Bind(exit)
}

// `for (init; test; update) body` (14.7.4.2): the head's scope holds its lexical bindings, which
// get a fresh copy per iteration (CreatePerIterationEnvironment, 14.7.4.4) before the first test
// and before each update.
FnGen.ForStmt(mut self, node: u32, n: prism.AstNode): GenError!void {
    labels := self.TakeLabels()
    try self.ResetCompletion()
    ex := int(n.a)
    init := self.br.extra[ex]
    test_n := self.br.extra[ex + 1]
    upd := self.br.extra[ex + 2]
    body := self.br.extra[ex + 3]
    parent := self.cur_scope
    sid := try self.OpenScope(prism.ScopeOpener(node, false), prism.ScopeKind.Block, parent)
    save := try self.InitScope(sid)
    init_using := init != 0 && self.br.nodes[int(init)].kind == prism.NodeKind.LexicalDecl && (self.br.nodes[int(init)].flags & prism.NodeFlagUsing) != 0
    init_async_using := init_using && (self.br.nodes[int(init)].flags & prism.NodeFlagAsync) != 0
    var uf: ?UsingFrame = none
    if init_using {
        uf = some(try self.OpenUsingScope(init_async_using))
    }
    if init != 0 {
        k := self.br.nodes[int(init)].kind
        if k == prism.NodeKind.VarDecl || k == prism.NodeKind.LexicalDecl {
            try self.Stmt(init)
        } else {
            try self.Discard(init)
        }
    }
    if !init_using {
        try self.CopyIterationCells(sid, save)
    }
    head := try self.Label()
    exit := try self.Label()
    cont := try self.Label()
    try self.OpenCtx(CtxKind.Loop, exit, cont, labels, NoReg, NoReg)
    try self.Bind(head)
    if test_n != 0 {
        try self.JumpIf(test_n, exit, false)
    }
    try self.Stmt(body)
    try self.Bind(cont)
    if !init_using {
        try self.CopyIterationCells(sid, save)
    }
    if upd != 0 {
        try self.Discard(upd)
    }
    try self.LoopTo(head)
    self.PopCtx()
    try self.Bind(exit)
    if u := uf {
        try self.CloseUsingScope(u)
    }
    try self.CloseScope(parent, save)
}

// CreatePerIterationEnvironment (14.7.4.4): each cell binding of the head gets a new cell
// holding its current value, so closures of the last iteration keep theirs; a register binding
// is already copied by value, and its new instance may be written again.
FnGen.CopyIterationCells(mut self, sid: u32, save: u32): GenError!void {
    s := int(sid)
    for k in int(self.lay.scope_start[s])..int(self.lay.scope_start[s + 1]) {
        d := int(self.lay.scope_decls[k])
        self.captured[d] = false
        if self.bs.decls[d].storage != prism.BindingStorage.Cell {
            continue
        }
        c := self.lay.decl_reg[d]
        t := try self.Temp()
        // The verifier requires the checked load even after initialization
        // for cells that can hold the TDZ marker (LV14).
        place := try self.PlaceOfLocalDecl(d, self.pos)
        try self.LoadInto(&place, t)
        try self.E2(ops.Op.NewCell, OpReg(c), OpReg(t))
        self.Free(t)
    }
    // Direct eval must see the same new cells as ordinary references.
    if save != NoReg {
        _ = try self.PushStaticScope(sid, save)
    }
}

// A new instance of each binding of the head's scope for one iteration of `for-in` or `for-of`
// (14.7.5.7 step 6.g.ii: a fresh environment per iteration), in its TDZ until the head binds it.
FnGen.FreshIterationBindings(mut self, sid: u32): GenError!void {
    s := int(sid)
    params := self.lay.params
    var hole_loaded := false
    for k in int(self.lay.scope_start[s])..int(self.lay.scope_start[s + 1]) {
        d := int(self.lay.scope_decls[k])
        dec := &self.bs.decls[d]
        self.inited[d] = false
        self.captured[d] = false
        reg := self.lay.decl_reg[d]
        if dec.storage == prism.BindingStorage.Cell {
            if !hole_loaded {
                try self.E1(ops.Op.LdHole, OpReg(self.lay.hole_reg))
                try self.cb.MarkTdzReg(Trunc[u16](self.lay.hole_reg - params - 1))
                hole_loaded = true
            }
            try self.E2(ops.Op.NewCell, OpReg(reg), OpReg(self.lay.hole_reg))
        } else if dec.has_tdz && reg != NoReg {
            try self.E1(ops.Op.LdHole, OpReg(reg))
        }
    }
}

// Binds a `for-in` or `for-of` head to the iteration's value `v` (14.7.5.7 step 6.g-h): a `var`
// declarator assigns, a lexical one initializes a fresh binding, any other head is an
// assignment target.
FnGen.HeadBind(mut self, lhs: u32, v: u32, sid: u32, save: u32): GenError!void {
    ln := self.br.nodes[int(lhs)]
    if ln.kind == prism.NodeKind.VarDecl || ln.kind == prism.NodeKind.LexicalDecl {
        item := self.br.nodes[int(DeclItems(self.br, ln)[0])]
        if ln.kind == prism.NodeKind.VarDecl {
            try self.BindPattern(item.a, v, BindMode.Var)
        } else {
            try self.FreshIterationBindings(sid)
            if save != NoReg {
                _ = try self.PushStaticScope(sid, save)
            }
            try self.BindPattern(item.a, v, BindMode.Init)
            if ln.flags & prism.NodeFlagUsing != 0 {
                if self.using_stack == NoReg {
                    fail GenInternal(pos: ln.pos)
                }
                hint: i32 = if (ln.flags & prism.NodeFlagAsync) != 0 { 1 } else { 0 }
                try self.S3(ops.Op.AddDisposable, OpReg(self.using_stack), OpReg(v), OpImm(hint))
            }
        }
        return
    }
    try self.BindPattern(lhs, v, BindMode.Assign)
}

// The right side sees uninitialized lexical bindings (14.7.5.6
// ForIn/OfHeadEvaluation). HeadBind creates distinct cells per iteration.
FnGen.OpenForInOf(mut self, node: u32, rhs: u32): GenError!(sid: u32, save: u32, obj: Val) {
    parent := self.cur_scope
    sid := try self.OpenScope(prism.ScopeOpener(node, false), prism.ScopeKind.Block, parent)
    save := try self.InitScope(sid)
    obj := try self.ExprTemp(rhs)
    if save != NoReg {
        try self.Move(self.lay.dynenv_reg, save)
    }
    return (sid: sid, save: save, obj: obj)
}

// `for (lhs in obj) body` (14.7.5): ForInPrepare's enumeration state, one ForInNext per
// iteration jumping out when it is exhausted.
FnGen.ForInStmt(mut self, node: u32, n: prism.AstNode): GenError!void {
    labels := self.TakeLabels()
    try self.ResetCompletion()
    ex := int(n.a)
    parent := self.cur_scope
    try self.ForInVarInitializer(self.br.extra[ex])
    h := try self.OpenForInOf(node, self.br.extra[ex + 1])
    st := try self.Temp()
    try self.E2(ops.Op.ForInPrepare, OpReg(st), OpReg(h.obj.reg))
    head := try self.Label()
    exit := try self.Label()
    cont := try self.Label()
    try self.OpenCtx(CtxKind.Loop, exit, cont, labels, NoReg, NoReg)
    try self.Bind(head)
    v := try self.Temp()
    idx := try self.cb.EmitForInNext(v, st, exit, try self.cb.AllocSlot(ops.OpMetaOf(ops.Op.ForInNext).slot_kind))
    try self.cb.MarkSourceAt(idx, self.pos, false)
    try self.HeadBind(self.br.extra[ex], v, h.sid, h.save)
    try self.Stmt(self.br.extra[ex + 2])
    try self.Bind(cont)
    try self.LoopTo(head)
    self.PopCtx()
    try self.Bind(exit)
    self.Free(v)
    self.Free(st)
    self.Release(h.obj)
    try self.CloseScope(parent, h.save)
}

// Annex B.3.5 Initializers in ForIn Statement Heads (esid sec-initializers-in-forin-statement-heads),
// ForInOfStatement : `for ( var BindingIdentifier Initializer in Expression ) Statement`, steps 1-5,
// before step 6's ForIn/OfHeadEvaluation (Prism admits the form only in sloppy code, for one name).
FnGen.ForInVarInitializer(mut self, lhs: u32): GenError!void {
    ln := self.br.nodes[int(lhs)]
    if ln.kind != prism.NodeKind.VarDecl {
        return
    }
    item := self.br.nodes[int(DeclItems(self.br, ln)[0])]
    if item.b == 0 {
        return
    }
    // Steps 1-2: ResolveBinding of the name; steps 3-4: NamedEvaluation or Evaluation of the
    // Initializer and GetValue; step 5: PutValue, as a `var` declarator's initializer does.
    try self.BindInit(item.a, item.b, BindMode.Var)
}

// `for (lhs of iterable) body` and `for await (lhs of iterable) body` (14.7.5): the iterator
// record in a run of three registers (iterator, nextMethod, done). Sync loops use `GetIterator` +
// `IterNext`; async loops use `GetAsyncIterator`, call `nextMethod` + `Await`, and unwind via
// `AsyncIteratorClose`.
FnGen.ForOfStmt(mut self, node: u32, n: prism.AstNode): GenError!void {
    labels := self.TakeLabels()
    try self.ResetCompletion()
    is_async := (n.flags & prism.NodeFlagAsync) != 0
    ex := int(n.a)
    parent := self.cur_scope
    h := try self.OpenForInOf(node, self.br.extra[ex + 1])
    rec := try self.Temp()
    next_fn := try self.Temp()
    done := try self.Temp()
    get_op := if is_async { ops.Op.GetAsyncIterator } else { ops.Op.GetIterator }
    try self.S2(get_op, OpReg(rec), OpReg(h.obj.reg))
    head := try self.Label()
    exit := try self.Label()
    cont := try self.Label()
    iter_ctx := if is_async { CtxKind.AsyncIter } else { CtxKind.Iter }
    try self.OpenCtx(iter_ctx, exit, cont, labels, rec, NoReg)
    try self.Bind(head)
    v := try self.Temp()
    if is_async {
        // ECMA-262 14.7.5.7 step 6.c-e: Call(nextMethod, iterator), Await, check .done, read .value.
        step_res := try self.Temp()
        try self.S4(ops.Op.Call, OpReg(step_res), OpReg(next_fn), OpReg(rec), OpRegRun(self.temp_base + self.temp_top, 0))
        try self.EmitAwaitReg(step_res, step_res)
        try self.E1(ops.Op.CheckIterResult, OpReg(step_res))
        try self.S3(ops.Op.GetNamed, OpReg(done), OpReg(step_res), try self.KnownAtomK(self.atoms.done, "done"))
        try self.CondJump(ops.Op.JmpTrue, done, exit)
        try self.S3(ops.Op.GetNamed, OpReg(v), OpReg(step_res), try self.KnownAtomK(self.atoms.value, "value"))
        self.Free(step_res)
    } else {
        try self.S2(ops.Op.IterNext, OpReg(v), OpReg(rec))
        try self.CondJump(ops.Op.JmpTrue, done, exit)
    }
    start := try self.Label()
    try self.Bind(start)
    first := self.cb.InstrCount()
    lhs_n := self.br.nodes[int(self.br.extra[ex])]
    is_using_lhs := lhs_n.kind == prism.NodeKind.LexicalDecl && (lhs_n.flags & prism.NodeFlagUsing) != 0
    is_async_using_lhs := is_using_lhs && (lhs_n.flags & prism.NodeFlagAsync) != 0
    if is_using_lhs {
        uf := try self.OpenUsingScope(is_async_using_lhs)
        try self.HeadBind(self.br.extra[ex], v, h.sid, h.save)
        try self.Stmt(self.br.extra[ex + 2])
        try self.CloseUsingScope(uf)
    } else {
        try self.HeadBind(self.br.extra[ex], v, h.sid, h.save)
        try self.Stmt(self.br.extra[ex + 2])
    }
    try self.Bind(cont)
    nonempty := self.cb.InstrCount() > first
    try self.LoopTo(head)
    try self.CloseUnwindCtx()
    if nonempty {
        if is_async {
            try self.CloseAsyncQuietlyHandler(start, cont, rec, done)
        } else {
            try self.CloseQuietlyHandler(start, cont, rec, done)
        }
    }
    try self.Bind(exit)
    self.Free(v)
    self.FreeFrom(rec)
    self.Release(h.obj)
    try self.CloseScope(parent, h.save)
}

// Abrupt-completion handler for `for await` loops: closes the async iterator quietly if not done,
// then rethrows the original exception (ECMA-262 7.4.9 AsyncIteratorClose).
FnGen.CloseAsyncQuietlyHandler(mut self, start: LabelId, end: LabelId, rec: u32, done: u32): GenError!void {
    h := try self.Label()
    rethrow := try self.Label()
    try self.Bind(h)
    kind := try self.Temp()
    val := try self.Temp()
    try self.E2(ops.Op.GetPending, OpReg(kind), OpReg(val))
    try self.CondJump(ops.Op.JmpTrue, done, rethrow)
    try self.EmitAsyncIterClose(rec, true)
    try self.Bind(rethrow)
    try self.E1(ops.Op.ReThrow, OpReg(val))
    self.Free(val)
    self.Free(kind)
    try self.cb.AddHandler(start, end, h, HandlerKind.Finally)
}

// `switch` (14.12.4): the discriminant compared with each case in order (CaseBlockEvaluation),
// through one SwitchInt table when every case is a distinct integer literal; the case bodies
// share one scope, in which no declaration is known to have run at a case label.
FnGen.SwitchStmt(mut self, node: u32, n: prism.AstNode): GenError!void {
    try self.ResetCompletion()
    disc := try self.ExprTemp(n.a)
    parent := self.cur_scope
    sid := try self.OpenScope(prism.ScopeOpener(node, false), prism.ScopeKind.Block, parent)
    save := try self.InitScope(sid)
    cases := self.br.extra[int(n.b) + 1..int(n.b) + 1 + int(self.br.extra[int(n.b)])]
    for c in cases {
        try self.HoistFunctions(sid, CaseItems(self.br, c))
    }
    exit := try self.Label()
    var targets := List[LabelId].New(self.a)
    var default_label := exit
    for c in cases {
        l := try self.Label()
        try targets.Push(l)
        if self.br.nodes[int(c)].a == 0 {
            default_label = l
        }
    }
    if !(try self.SwitchTable(disc.reg, cases, targets.Items(), default_label)) {
        try self.CompareChain(disc.reg, cases, targets.Items(), default_label)
    }
    try self.OpenCtx(CtxKind.Switch, exit, exit, self.NoLabels(), NoReg, NoReg)
    var sw_using := false
    var sw_async_using := false
    for c in cases {
        cu := HasDirectUsing(self.br, CaseItems(self.br, c))
        if cu.has_using {
            sw_using = true
        }
        if cu.has_async {
            sw_async_using = true
        }
    }
    var uf: ?UsingFrame = none
    if sw_using {
        uf = some(try self.OpenUsingScope(sw_async_using))
    }
    // The hoisted functions above ran before every case; a declaration in a case did not.
    outer := self.switch_scope
    mark := self.case_inits.Len()
    self.switch_scope = sid
    for i in 0..cases.Len() {
        try self.Bind(targets.Items()[i])
        self.ForgetCaseInits(mark)
        for st in CaseItems(self.br, cases[i]) {
            try self.Stmt(st)
        }
    }
    self.ForgetCaseInits(mark)
    self.switch_scope = outer
    if u := uf {
        try self.CloseUsingScope(u)
    }
    self.PopCtx()
    try self.Bind(exit)
    try self.CloseScope(parent, save)
    self.Release(disc)
}

// The statements of a case clause.
CaseItems(br: &prism.BodyRecord, c: u32): []u32 from br {
    cn := br.nodes[int(c)]
    span := int(cn.b)
    return br.extra[span + 1..span + 1 + int(br.extra[span])]
}

// A `case` label is entered from elsewhere: the switch scope's declarations initialized since
// the last label (case_inits from `mark`) are no longer known to have run. Each declaration is
// forgotten once, so the switch costs O(cases + declarations).
FnGen.ForgetCaseInits(mut self, mark: int) {
    for i in mark..self.case_inits.Len() {
        self.inited[int(self.case_inits.Items()[i])] = false
    }
    self.case_inits.Truncate(mark)
}

// Dispatches through one SwitchInt table when every case test is an integer literal; false
// (nothing emitted) otherwise. A repeated key keeps its first case, as the comparisons would.
// String cases could use SwitchStr once runtime atoms map them.
FnGen.SwitchTable(mut self, disc: u32, cases: []u32, targets: []LabelId, default_label: LabelId): GenError!bool {
    var keys := List[PendingSwitchCase].New(self.a)
    var seen := Map[u64, u32].New(self.a)
    for i in 0..cases.Len() {
        test_n := self.br.nodes[int(cases[i])].a
        if test_n == 0 {
            continue
        }
        v := self.SmallInt(test_n) else {
            return false
        }
        key := u64(Trunc[u32](i64(v)))
        if !seen.Has(&key) {
            try seen.Set(key, 0)
            try keys.Push(PendingSwitchCase(is_str: false, int_key: v, str_atom: 0, target_label: targets[i]))
        }
    }
    if keys.Len() < 2 {
        return false
    }
    k := try self.cb.EmitSwitchTable(default_label, keys.Items())
    try self.E2(ops.Op.SwitchInt, OpReg(disc), OpConst(k))
    return true
}

// The general dispatch: `disc === test` for each case in order, then the default.
FnGen.CompareChain(mut self, disc: u32, cases: []u32, targets: []LabelId, default_label: LabelId): GenError!void {
    for i in 0..cases.Len() {
        test_n := self.br.nodes[int(cases[i])].a
        if test_n == 0 {
            continue
        }
        t := try self.Temp()
        _ = try self.Expr(test_n, some(t))
        try self.S3(ops.Op.StrictEq, OpReg(t), OpReg(disc), OpReg(t))
        try self.CondJump(ops.Op.JmpTrue, t, targets[i])
        self.Free(t)
    }
    try self.Jump(default_label)
}
