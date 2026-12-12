// Why: ECMAScript statements, lexical declarations, using/await-using blocks, shared structs, and with
// statements require scoped lowering.
//
// What: FnGen statement dispatch, lexical/function/shared-struct declaration lowering, and disposable
// resource block helpers.
//
// How: enters/exits scope records around blocks and headers, encodes SharedStructDecl metadata
// trailers, wraps using blocks with AddDisposable/DisposeResources handlers, and tracks script
// completion values.

import prism
import spectrum.ops

// Emits the statement `node`.
FnGen.Stmt(mut self, node: u32): GenError!void {
    if node == 0 {
        return
    }
    n := self.br.nodes[int(node)]
    prev := try self.Enter(n.pos)
    defer self.Leave(prev)
    if n.kind != prism.NodeKind.Block && n.kind != prism.NodeKind.LabelledStmt && n.kind != prism.NodeKind.EmptyStmt {
        try self.MarkStmt(n.pos)
    }
    match n.kind {
        .EmptyStmt {}
        .ExprStmt { try self.ExprStmt(n.a) }
        .Block { try self.BlockStmt(node, n) }
        .VarDecl { try self.VarDecl(n) }
        .LexicalDecl { try self.LexicalDecl(n) }
        .FunctionDecl { try self.FunctionDeclStmt(n) }
        .IfStmt { try self.IfStmt(n) }
        .WhileStmt { try self.WhileStmt(n) }
        .DoWhileStmt { try self.DoWhileStmt(n) }
        .ForStmt { try self.ForStmt(node, n) }
        .ForInStmt { try self.ForInStmt(node, n) }
        .ForOfStmt { try self.ForOfStmt(node, n) }
        .SwitchStmt { try self.SwitchStmt(node, n) }
        .BreakStmt { try self.BreakStmt(n, false) }
        .ContinueStmt { try self.BreakStmt(n, true) }
        .ReturnStmt { try self.ReturnStmt(n) }
        .ThrowStmt {
            v := try self.Expr(n.a, none)
            try self.E1(ops.Op.Throw, OpReg(v.reg))
            self.Release(v)
        }
        .TryStmt { try self.TryStmt(n) }
        .LabelledStmt { try self.LabelledStmt(node) }
        .WithStmt { try self.WithStmt(n) }
        .DebuggerStmt { try self.E0(ops.Op.Debugger) }
        .SharedStructDecl { try self.SharedStructDecl(n) }
        .ClassDecl { try self.ClassDecl(node, n) }
        .ImportDecl | .ExportAll {}
        .ExportDecl { try self.ExportDeclStmt(n) }
        .ExportDefaultDecl { try self.ExportDefaultStmt(n) }
        _ { fail GenInternal(pos: n.pos) }
    }
}

// An expression statement (14.5.1): its value is a script's completion value (16.1.6), and
// nothing in a function.
FnGen.ExprStmt(mut self, expr: u32): GenError!void {
    if self.lay.completion_reg == NoReg {
        try self.Discard(expr)
        return
    }
    _ = try self.Expr(expr, some(self.lay.completion_reg))
}

// A statement whose completion is UpdateEmpty(C, undefined) (`if`, the loops, `switch`, `with`,
// `try`; 14.6.2, 14.7.1.1, 14.12.4, 14.11.2, 14.15.3) starts a script's completion value over at
// undefined: the value it ends with is its body's last one, or undefined.
FnGen.ResetCompletion(mut self): GenError!void {
    if self.lay.completion_reg != NoReg {
        try self.E1(ops.Op.LdUndef, OpReg(self.lay.completion_reg))
    }
}

// The statements of a Block node.
BlockItems(br: &prism.BodyRecord, n: prism.AstNode): []u32 from br {
    span := int(n.a)
    cnt := int(br.extra[span])
    return br.extra[span + 1..span + 1 + cnt]
}

// Whether any statement directly in `stmts` is a `using` or `await using` declaration.
HasDirectUsing(br: &prism.BodyRecord, stmts: []u32): (has_using: bool, has_async: bool) {
    var has_u := false
    var has_a := false
    for st in stmts {
        n := br.nodes[int(st)]
        if n.kind == prism.NodeKind.LexicalDecl && (n.flags & prism.NodeFlagUsing) != 0 {
            has_u = true
            if (n.flags & prism.NodeFlagAsync) != 0 {
                has_a = true
            }
        }
    }
    return (has_using: has_u, has_async: has_a)
}

// Active Explicit Resource Management disposal scope (`using` / `await using`, ECMA-262 7.5).
struct UsingFrame {
    stack: u32
    kind: u32
    val: u32
    dyn_save: u32
    start: LabelId
    after: LabelId
    first: int
    prev_stack: u32
    is_async: bool
}

// Opens a disposal scope covering subsequent statements until CloseUsingScope.
FnGen.OpenUsingScope(mut self, is_async: bool): GenError!UsingFrame {
    stack := try self.Temp()
    kind := try self.Temp()
    val := try self.Temp()
    dyn_save := try self.SaveDynEnv()
    try self.E1(ops.Op.LdUndef, OpReg(stack))
    after := try self.Label()
    try self.OpenCtx(CtxKind.Finally, after, after, self.NoLabels(), kind, val)
    start := try self.Label()
    try self.Bind(start)
    first := self.cb.InstrCount()
    prev_stack := self.using_stack
    self.using_stack = stack
    return UsingFrame(
        stack: stack,
        kind: kind,
        val: val,
        dyn_save: dyn_save,
        start: start,
        after: after,
        first: first,
        prev_stack: prev_stack,
        is_async: is_async,
    )
}

// Closes a disposal scope, emitting DisposeResources (+ Await for `await using`) + SwitchCompletion.
FnGen.CloseUsingScope(mut self, uf: UsingFrame): GenError!void {
    self.using_stack = uf.prev_stack
    end := try self.Label()
    try self.Bind(end)
    nonempty := self.cb.InstrCount() > uf.first
    c := self.ctx.Pop() else {
        fail GenInternal(pos: self.pos)
    }
    routes := try self.TakeRoutes(&c)
    entry := try self.Label()
    try self.E2(ops.Op.LdInt, OpReg(uf.kind), OpImm(CompletionNormal))
    if routes.Len() > 0 || nonempty {
        try self.Jump(entry)
    }
    for i in 0..routes.Len() {
        try self.Bind(routes[i].stub)
        try self.E2(ops.Op.LdInt, OpReg(uf.kind), OpImm(CompletionJumpBase + Trunc[i32](i)))
        try self.Jump(entry)
    }
    if nonempty {
        h := try self.Label()
        try self.Bind(h)
        try self.HandlerEntry(uf.kind, uf.val, uf.dyn_save)
        try self.cb.AddHandler(uf.start, end, h, HandlerKind.Finally)
    }
    try self.Bind(entry)
    try self.E3(ops.Op.DisposeResources, OpReg(uf.stack), OpReg(uf.kind), OpReg(uf.val))
    if uf.is_async {
        // An exit before the first await using leaves no promise to await.
        done := try self.Label()
        _ = try self.cb.EmitCondJump(ops.Op.JmpNullish, uf.stack, done)
        try self.EmitAwaitReg(uf.stack, uf.stack)
        try self.Bind(done)
    }
    try self.EndFinally(uf.kind, uf.val, routes, uf.after)
    try self.Bind(uf.after)
    if uf.dyn_save != NoReg {
        self.Free(uf.dyn_save)
    }
    self.Free(uf.val)
    self.Free(uf.kind)
    self.Free(uf.stack)
}

// Emits a statement list, wrapping it in a disposal scope when any statement is `using` / `await using`.
FnGen.EmitStmtList(mut self, stmts: []u32): GenError!void {
    uinfo := HasDirectUsing(self.br, stmts)
    if !uinfo.has_using {
        for st in stmts {
            try self.Stmt(st)
        }
        return
    }
    uf := try self.OpenUsingScope(uinfo.has_async)
    for st in stmts {
        try self.Stmt(st)
    }
    try self.CloseUsingScope(uf)
}

// A block (14.2.2): its own scope, its declarations instantiated at entry (14.2.3).
FnGen.BlockStmt(mut self, node: u32, n: prism.AstNode): GenError!void {
    items := BlockItems(self.br, n)
    parent := self.cur_scope
    sid := try self.OpenScope(prism.ScopeOpener(node, false), prism.ScopeKind.Block, parent)
    save := try self.EnterScope(sid, items)
    try self.EmitStmtList(items)
    try self.CloseScope(parent, save)
}

// A statement in a scope of its own (Prism's ScopeWalkArm): an `if` arm, a `with` body.
FnGen.ArmStmt(mut self, stmt: u32, kind: prism.ScopeKind): GenError!void {
    parent := self.cur_scope
    sid := try self.OpenScope(prism.ScopeOpener(stmt, true), kind, parent)
    var one: [1]u32 = [stmt]
    save := try self.EnterScope(sid, &one)
    try self.Stmt(stmt)
    try self.CloseScope(parent, save)
}

// The declarators of a `var` or lexical declaration.
DeclItems(br: &prism.BodyRecord, n: prism.AstNode): []u32 from br {
    span := int(n.a)
    cnt := int(br.extra[span])
    return br.extra[span + 1..span + 1 + cnt]
}

// `var` (14.3.2.1): each declarator with an initializer assigns through PutValue; one
// without does nothing (the binding was made at entry).
FnGen.VarDecl(mut self, n: prism.AstNode): GenError!void {
    for it in DeclItems(self.br, n) {
        item := self.br.nodes[int(it)]
        if item.b != 0 {
            try self.BindInit(item.a, item.b, BindMode.Var)
        }
    }
}

// `let`, `const`, `using`, and `await using` (14.3.1.1, Explicit Resource Management).
FnGen.LexicalDecl(mut self, n: prism.AstNode): GenError!void {
    if n.flags & prism.NodeFlagUsing != 0 {
        if self.using_stack == NoReg {
            fail GenInternal(pos: n.pos)
        }
        hint: i32 = if (n.flags & prism.NodeFlagAsync) != 0 { 1 } else { 0 }
        for it in DeclItems(self.br, n) {
            item := self.br.nodes[int(it)]
            if item.b == 0 {
                fail GenInternal(pos: item.pos)
            }
            v := try self.ExprTemp(item.b)
            try self.BindPattern(item.a, v.reg, BindMode.Init)
            try self.S3(ops.Op.AddDisposable, OpReg(self.using_stack), OpReg(v.reg), OpImm(hint))
            self.Release(v)
        }
        return
    }
    for it in DeclItems(self.br, n) {
        item := self.br.nodes[int(it)]
        if item.b != 0 {
            try self.BindInit(item.a, item.b, BindMode.Init)
        } else {
            try self.InitUndefined(item.a)
        }
    }
}

// `let x;` (14.3.1.2: LexicalBinding : BindingIdentifier, always a name): the binding initialized
// to undefined, straight into its register when it has one.
FnGen.InitUndefined(mut self, ident: u32): GenError!void {
    pn := self.br.nodes[int(ident)]
    if pn.kind != prism.NodeKind.BindingIdent {
        fail GenInternal(pos: pn.pos)
    }
    p := try self.PlaceOfDecl(pn.a, pn.pos)
    if p.kind == PlaceKind.Reg {
        try self.E1(ops.Op.LdUndef, OpReg(p.index))
        try self.Init(&p, p.index)
        return
    }
    t := try self.Temp()
    try self.E1(ops.Op.LdUndef, OpReg(t))
    try self.Init(&p, t)
    self.Free(t)
}

// Binds `pattern` to the value of `init`: a lone name in a register takes the value straight
// into it; the initializer's own reads of the name go through its TDZ check first.
FnGen.BindInit(mut self, pattern: u32, init: u32, mode: BindMode): GenError!void {
    pn := self.br.nodes[int(pattern)]
    if pn.kind == prism.NodeKind.BindingIdent && mode == BindMode.Var && self.lay.dynenv_reg != NoReg {
        p := try self.PlaceOfDecl(pn.a, pn.pos)
        if p.kind == PlaceKind.Dynamic {
            // ECMA-262 14.3.2 resolves the target before the initializer.
            ref := try self.ResolveDynamic(&p)
            v := try self.ExprTemp(init)
            try self.RefSet(&ref, v.reg)
            self.Release(v)
            self.CloseRef(&ref)
            return
        }
    }
    if pn.kind == prism.NodeKind.BindingIdent && IsSingleWrite(self.br, init) {
        p := try self.PlaceOfDecl(pn.a, pn.pos)
        if p.kind == PlaceKind.Reg && mode == BindMode.Init {
            _ = try self.Expr(init, some(p.index))
            try self.Init(&p, p.index)
            return
        }
        if r := self.DirectTarget(&p) {
            _ = try self.Expr(init, some(r))
            try self.Store(&p, r)
            return
        }
    }
    t := try self.ExprTemp(init)
    try self.BindPattern(pattern, t.reg, mode)
    self.Release(t)
}

// A function declaration's statement (14.1.1: empty, its binding made at scope entry), except
// Annex B.3.2: a sloppy block-level function also assigns its var binding here.
FnGen.FunctionDeclStmt(mut self, n: prism.AstNode): GenError!void {
    d := self.DeclIn(self.cur_scope, n.b) else {
        return
    }
    dec := &self.bs.decls[d]
    if !dec.is_annex_b_hoisted || dec.annex_b_var_decl_id == 0xFFFF_FFFF {
        return
    }
    from := try self.PlaceOfLocalDecl(d, n.pos)
    to := try self.PlaceOfLocalDecl(int(dec.annex_b_var_decl_id), n.pos)
    v := try self.Load(&from, none)
    if to.kind == PlaceKind.Dynamic {
        // B.3.2.3 copies the block function to the variable environment.
        try self.InitEvalFunction(to.atom, v.reg)
    } else {
        try self.Store(&to, v.reg)
    }
    self.Release(v)
}

// `shared struct Name [extends Base] { ... }`: encodes a StructBlueprint constant
// evaluates heritage, computed keys (ToPropertyKey), and field initializers into live registers across
// `CreateSharedStruct` (`d Reg, k Const(CStruct)`). Plain static structs emit the compact 5 + 5*N-byte
// payload (`u32 name_atom, u8 0, N * (u8 0, u32 field_atom)`); structs with `extends`, computed keys,
// or initializers set header bit 1 (`0x02`) and append the register trailer `(u16 sup_reg, N * (u16 key_reg, u16 init_reg))`.
FnGen.SharedStructDecl(mut self, n: prism.AstNode): GenError!void {
    ex_i := int(n.a)
    name_atom := self.br.extra[ex_i]
    super_expr := self.br.extra[ex_i + 1]
    field_count := self.br.extra[ex_i + 2]
    field_nodes := self.br.extra[ex_i + 3..ex_i + 3 + int(field_count)]

    var live_temps := List[u32].New(self.a)
    var sup_reg: u16 = 0xFFFF
    if super_expr != 0 {
        sr := try self.Temp()
        _ = try self.Expr(super_expr, some(sr))
        try live_temps.Push(sr)
        sup_reg = Trunc[u16](sr)
    }

    var has_computed := false
    var has_init := false
    var key_regs := List[u16].New(self.a)
    var init_regs := List[u16].New(self.a)
    var payload := List[u8].New(self.a)
    try PushU32LE(mut payload, self.map.Of(name_atom))
    // Header flags byte patched below once has_computed / has_init are known.
    try payload.Push(if super_expr != 0 { 1 } else { 0 })

    for f_idx in field_nodes {
        fn_node := self.br.nodes[int(f_idx)]
        self.pos = fn_node.pos
        computed := (fn_node.flags & prism.NodeFlagComputed) != 0
        var fflags: u8 = 0
        var fatom: u32 = 0
        var kreg: u16 = 0xFFFF
        var ireg: u16 = 0xFFFF
        if computed {
            has_computed = true
            fflags = fflags | 1
            kr := try self.KeyValue(fn_node.a)
            try live_temps.Push(kr)
            kreg = Trunc[u16](kr)
        } else if atom := self.StaticKey(self.br.nodes[int(fn_node.a)], false) {
            fatom = self.map.Of(atom)
        } else {
            // Numeric literal key or uninterned string literal key: evaluate once as property key.
            has_computed = true
            fflags = fflags | 1
            kr := try self.KeyValue(fn_node.a)
            try live_temps.Push(kr)
            kreg = Trunc[u16](kr)
        }
        if fn_node.b != 0 {
            has_init = true
            fflags = fflags | 2
            ir := try self.Temp()
            _ = try self.Expr(fn_node.b, some(ir))
            try live_temps.Push(ir)
            ireg = Trunc[u16](ir)
        }
        try payload.Push(fflags)
        try PushU32LE(mut payload, fatom)
        try key_regs.Push(kreg)
        try init_regs.Push(ireg)
    }

    if super_expr != 0 || has_computed || has_init {
        payload.ItemsMut()[4] = payload.Items()[4] | 2
        try PushU16LE(mut payload, sup_reg)
        for i in 0..int(field_count) {
            try PushU16LE(mut payload, key_regs.Items()[i])
            try PushU16LE(mut payload, init_regs.Items()[i])
        }
    }

    self.pos = n.pos
    k := try self.cb.consts.AddStructBlueprint(field_count, payload.Items())
    d := self.DeclIn(self.cur_scope, name_atom) else {
        fail GenInternal(pos: n.pos)
    }
    p := try self.PlaceOfLocalDecl(d, n.pos)
    if p.kind == PlaceKind.Reg {
        try self.E2(ops.Op.CreateSharedStruct, OpReg(p.index), OpConst(k))
        try self.Init(&p, p.index)
    } else {
        t := try self.Temp()
        try self.E2(ops.Op.CreateSharedStruct, OpReg(t), OpConst(k))
        try self.Init(&p, t)
        self.Free(t)
    }
    var li := live_temps.Len()
    for li > 0 {
        li -= 1
        self.Free(live_temps.Items()[li])
    }
}

// `if` (14.6.2): each arm in a scope of its own (Annex B.3.3).
FnGen.IfStmt(mut self, n: prism.AstNode): GenError!void {
    try self.ResetCompletion()
    ex := int(n.b)
    then := self.br.extra[ex]
    alt := self.br.extra[ex + 1]
    els := try self.Label()
    try self.JumpIf(n.a, els, false)
    try self.ArmStmt(then, prism.ScopeKind.Block)
    if alt == 0 {
        try self.Bind(els)
        return
    }
    end := try self.Label()
    try self.Jump(end)
    try self.Bind(els)
    try self.ArmStmt(alt, prism.ScopeKind.Block)
    try self.Bind(end)
}

// `return` (14.10.1): a value returns at once, or, when contexts must unwind first, travels
// to the return label in `ret_reg` (gen_control.mk). In async generators, `return expr` awaits
// `expr` before unwinding or completing (15.6.5); async functions emit `AsyncReturn`.
FnGen.ReturnStmt(mut self, n: prism.AstNode): GenError!void {
    is_async := IsAsyncFnKind(self.br.kind)
    is_async_gen := IsAsyncGeneratorKind(self.br.kind)
    if !self.HasUnwinding() {
        v := if n.a != 0 {
            if is_async_gen { try self.ExprTemp(n.a) } else { try self.Expr(n.a, none) }
        } else {
            try self.LoadSimple(ops.Op.LdUndef, none)
        }
        if is_async_gen && n.a != 0 {
            try self.EmitAwaitReg(v.reg, v.reg)
        }
        op := if is_async { ops.Op.AsyncReturn } else { ops.Op.Return }
        try self.E1(op, OpReg(v.reg))
        self.Release(v)
        return
    }
    r := self.lay.ret_reg
    if n.a != 0 {
        _ = try self.Expr(n.a, some(r))
        if is_async_gen {
            try self.EmitAwaitReg(r, r)
        }
    } else {
        try self.E1(ops.Op.LdUndef, OpReg(r))
    }
    try self.JumpOut(-1, false)
}

// `with` (ECMA-262 14.11.2): the object's entry on the `dynenv` chain for the body (PushWith),
// restored on every way out.
FnGen.WithStmt(mut self, n: prism.AstNode): GenError!void {
    env := self.lay.dynenv_reg
    if env == NoReg {
        fail GenInternal(pos: n.pos)
    }
    try self.ResetCompletion()
    o := try self.Expr(n.a, none)
    save := try self.Temp()
    try self.Move(save, env)
    try self.E3(ops.Op.PushWith, OpReg(env), OpReg(o.reg), OpReg(save))
    try self.PushCtx(CtxKind.DynScope, save, NoReg)
    try self.ArmStmt(n.b, prism.ScopeKind.With)
    try self.Move(env, save)
    try self.CloseUnwindCtx()
    self.Free(save)
    self.Release(o)
}
