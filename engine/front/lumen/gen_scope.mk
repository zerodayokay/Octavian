// Why: block, catch, and with scopes must initialize TDZ bindings, create closure cells, push static
// dynenv entries, and create nested closures.
//
// What: ScopeEntryTdz, ScopeEntryConst, and FnGen scope initialization, dynenv, and closure helpers.
//
// How: looks up each scope by its opener node, initializes TDZ registers and cells on entry, builds
// static ScopeDesc payloads when dynenv chains are active, and marks value-captured declarations on
// CreateClosure.

import prism
import spectrum.ops

/// A ScopeDesc entry's flag: the binding has a TDZ.
export const ScopeEntryTdz: u8 = 1
/// A ScopeDesc entry's flag: the binding is immutable.
export const ScopeEntryConst: u8 = 2
/// EvalDeclarationInstantiation must not hoist a var past this binding.
export const ScopeEntryBlocksVar: u8 = 1 << 2
/// A function expression's immutable binding only rejects strict writes.
export const ScopeEntryFunctionName: u8 = 1 << 3

// Opens Prism's scope 0, which must be `kind`, and instantiates its bindings.
FnGen.EnterRootScope(mut self, kind: prism.ScopeKind): GenError!void {
    if self.bs.scopes.Len() == 0 || self.bs.scopes[0].kind != kind {
        fail GenInternal(pos: self.br.start_pos)
    }
    self.cur_scope = 0
    _ = try self.InitScope(0)
}

// Opens the scope `opener` (prism.ScopeOpener) opens, which must be a `kind` scope under `parent`.
FnGen.OpenScope(mut self, opener: u64, kind: prism.ScopeKind, parent: u32): GenError!u32 {
    sid := self.bs.ScopeOpenedBy(opener) else {
        fail GenInternal(pos: self.pos)
    }
    return try self.SelectScope(sid, kind, parent)
}

// Opens the separate variable scope of a function with a non-simple parameter list (10.2.11
// step 28), under the parameter scope 0.
FnGen.OpenVarScope(mut self): GenError!u32 {
    return try self.SelectScope(self.VarScope(), prism.ScopeKind.Function, 0)
}

// Makes `sid` the current scope once Prism's record says it is a `kind` scope under `parent`;
// its bindings are instantiated by InitScope or EnterScope.
FnGen.SelectScope(mut self, sid: u32, kind: prism.ScopeKind, parent: u32): GenInternal!u32 {
    if int(sid) >= self.bs.scopes.Len() {
        fail GenInternal(pos: self.pos)
    }
    sc := &self.bs.scopes[int(sid)]
    if sc.kind != kind || sc.parent_scope_id != Trunc[i32](parent) {
        fail GenInternal(pos: self.pos)
    }
    self.cur_scope = sid
    return sid
}

// Instantiates scope `sid`'s bindings at its entry: TDZ registers get the hole (LV14) and TDZ
// cells a cell holding it; other cells start undefined; a scope that `with` code may name
// pushes its static DynEnv entry, before any closure of the scope is made. Returns the register
// saving the outer DynEnv entry, or NoReg. The caller hoists the scope's functions next.
FnGen.InitScope(mut self, sid: u32): GenError!u32 {
    s := int(sid)
    params := self.lay.params
    var hole_loaded := false
    var undef := NoReg
    for k in int(self.lay.scope_start[s])..int(self.lay.scope_start[s + 1]) {
        d := int(self.lay.scope_decls[k])
        dec := &self.bs.decls[d]
        self.inited[d] = false
        self.captured[d] = false
        if dec.kind == prism.DeclKind.Param && self.br.has_simple_params {
            self.inited[d] = true
            continue
        }
        reg := self.lay.decl_reg[d]
        self.NoteTdzRegister(reg, if dec.has_tdz && dec.storage != prism.BindingStorage.Cell { Trunc[i32](d) } else { -1 })
        if dec.kind == prism.DeclKind.FunctionName {
            if !self.bs.scopes[s].needs_static_desc {
                try self.InitFunctionName(dec, reg)
            }
            self.inited[d] = true
            continue
        }
        match dec.storage {
            .Register | .CapturedValue {
                if dec.has_tdz {
                    try self.E1(ops.Op.LdHole, OpReg(reg))
                    try self.cb.MarkTdzReg(Trunc[u16](reg - params - 1))
                }
            }
            .Cell {
                if dec.has_tdz {
                    if !hole_loaded {
                        try self.E1(ops.Op.LdHole, OpReg(self.lay.hole_reg))
                        try self.cb.MarkTdzReg(Trunc[u16](self.lay.hole_reg - params - 1))
                        hole_loaded = true
                    }
                    try self.E2(ops.Op.NewCell, OpReg(reg), OpReg(self.lay.hole_reg))
                } else if Trunc[i32](d) == self.lay.args_decl {
                    // A `var arguments` cell starts holding the object (10.2.11 step 28.f.i.4).
                    try self.E2(ops.Op.NewCell, OpReg(reg), OpReg(self.lay.args_reg))
                } else {
                    if undef == NoReg {
                        undef = try self.Temp()
                        try self.E1(ops.Op.LdUndef, OpReg(undef))
                    }
                    try self.E2(ops.Op.NewCell, OpReg(reg), OpReg(undef))
                }
            }
            .Global | .ModuleBinding {}
        }
    }
    if undef != NoReg {
        self.Free(undef)
    }
    return try self.PushStaticScope(sid, NoReg)
}

// ECMA-262 15.2.5 InstantiateOrdinaryFunctionExpression (sec-runtime-semantics-instantiateordinaryfunctionexpression)
// The binding lives outside parameters and eval-created vars. Give it a
// separate static entry before either of those environments is pushed.
FnGen.PushFunctionNameEntry(mut self): GenError!void {
    env := self.lay.dynenv_reg
    if env == NoReg || self.br.name_atom == prism.NoAtom || !self.bs.scopes[0].needs_static_desc {
        return
    }
    d := self.DeclIn(0, self.br.name_atom) else { return }
    dec := &self.bs.decls[d]
    if dec.kind != prism.DeclKind.FunctionName {
        return
    }
    reg := self.lay.decl_reg[d]
    try self.InitFunctionName(dec, reg)
    var payload := List[u8].New(self.a)
    try PushU32LE(mut payload, self.map.Of(dec.name_atom))
    try payload.Push(ScopeEntryFunctionName)
    k := try self.cb.consts.AddScopeDesc(1, payload.Items())
    try self.E4(ops.Op.PushStaticScope, OpReg(env), OpRegRun(reg, 1), OpReg(env), OpConst(k))
}

// 15.2.5 step 3.e (InstantiateOrdinaryFunctionExpression): a named function expression's own name
// (Prism's FunctionName declaration `dec`, in `reg`) is bound to the closure itself, the running
// function (frame cell 5).
FnGen.InitFunctionName(mut self, dec: &prism.BindingDecl, reg: u32): GenError!void {
    if dec.storage != prism.BindingStorage.Cell {
        try self.E1(ops.Op.LdCallee, OpReg(reg))
        return
    }
    t := try self.Temp()
    try self.E1(ops.Op.LdCallee, OpReg(t))
    try self.E2(ops.Op.NewCell, OpReg(reg), OpReg(t))
    self.Free(t)
}

// Whether a script-scope declaration of `kind` is lexical (`let`, `const`, `class`, `using`,
// `await using`, or `shared struct`), which DeclareGlobals creates in TDZ and InitGlobalLexical initializes (16.1.7).
IsLexicalDecl(kind: prism.DeclKind): bool {
    return match kind {
        .Let | .Const | .Class | .Using | .AwaitUsing | .SharedStruct { true }
        _ { false }
    }
}

// Checked builds: register `reg` now holds declaration `d` (-1: none with a TDZ), for Move's
// assertion (gen_emit.mk).
FnGen.NoteTdzRegister(mut self, reg: u32, d: i32) {
    base := self.lay.params + 1
    if reg != NoReg && reg >= base && int(reg - base) < self.tdz_of.Len() {
        self.tdz_of[int(reg - base)] = d
    }
}

// Instantiates scope `sid`'s bindings and its hoisted functions among `stmts`.
FnGen.EnterScope(mut self, sid: u32, stmts: []u32): GenError!u32 {
    save := try self.InitScope(sid)
    try self.HoistFunctions(sid, stmts)
    return save
}

// Makes the closures of the function declarations among `stmts` and binds them in scope `sid`
// (10.2.11 step 36, 14.2.3 step 3.b, 16.2.1.6.4): they exist before any statement of the scope runs.
FnGen.HoistFunctions(mut self, sid: u32, stmts: []u32): GenError!void {
    for st in stmts {
        var n := self.br.nodes[int(st)]
        // A labelled function declaration is declared as an unlabelled one (B.3.1; 14.13.1).
        for n.kind == prism.NodeKind.LabelledStmt {
            n = self.br.nodes[int(n.b)]
        }
        // Unwrap `export function f() {}` and `export default function [f]() {}` in modules.
        var is_anon_default := false
        if n.kind == prism.NodeKind.ExportDecl {
            decl_n := self.br.extra[int(n.a)]
            if decl_n == 0 {
                continue
            }
            n = self.br.nodes[int(decl_n)]
        } else if n.kind == prism.NodeKind.ExportDefaultDecl {
            inner := self.br.nodes[int(n.a)]
            if inner.kind != prism.NodeKind.FunctionDecl {
                continue
            }
            n = inner
            is_anon_default = n.b == prism.NoAtom
        }
        if n.kind != prism.NodeKind.FunctionDecl {
            continue
        }
        self.pos = n.pos
        if is_anon_default {
            mp := self.mod_plan else {
                fail GenInternal(pos: n.pos)
            }
            if mp.default_slot < 0 {
                fail GenInternal(pos: n.pos)
            }
            t := try self.Temp()
            try self.Closure(n.a, t)
            try self.E2(ops.Op.StModuleVar, OpReg(t), OpIndex(Trunc[u32](mp.default_slot)))
            self.Free(t)
            continue
        }
        d := self.DeclIn(sid, n.b) else {
            fail GenInternal(pos: n.pos)
        }
        p := try self.PlaceOfLocalDecl(d, n.pos)
        if t := self.DirectTarget(&p) {
            try self.Closure(n.a, t)
            try self.Init(&p, t)
        } else {
            t := try self.Temp()
            try self.Closure(n.a, t)
            try self.Init(&p, t)
            self.Free(t)
        }
    }
}

// Pushes scope `sid`'s static DynEnv entry when `with` code may name its cells (
// PushStaticScope): its cells are one register run (gen_plan.mk), and its descriptor names
// them in run order. The payload: per cell its atom (u32) and flags (ScopeEntryTdz,
// ScopeEntryConst, ScopeEntryBlocksVar). The root scope extends the chain in place. An inner scope saves the outer
// entry, which CloseScope and every jump out of the scope restore. Replacing
// a loop entry reuses its saved parent without opening another jump context.
FnGen.PushStaticScope(mut self, sid: u32, saved_parent: u32): GenError!u32 {
    if self.lay.dynenv_reg == NoReg || !self.bs.scopes[int(sid)].needs_static_desc {
        return NoReg
    }
    s := int(sid)
    var first := NoReg
    var count: u32 = 0
    var payload := List[u8].New(self.a)
    for k in int(self.lay.scope_start[s])..int(self.lay.scope_start[s + 1]) {
        d := int(self.lay.scope_decls[k])
        dec := &self.bs.decls[d]
        // DeclareFunctionNames appended this after the other declarations.
        // Its outer entry already exists, leaving the other cells contiguous.
        if dec.storage != prism.BindingStorage.Cell || dec.kind == prism.DeclKind.FunctionName {
            continue
        }
        if first == NoReg {
            first = self.lay.decl_reg[d]
        }
        try PushU32LE(mut payload, self.map.Of(dec.name_atom))
        var flags: u8 = 0
        if dec.has_tdz {
            flags = flags | ScopeEntryTdz
        }
        if dec.kind == prism.DeclKind.Const || dec.kind == prism.DeclKind.Using || dec.kind == prism.DeclKind.AwaitUsing {
            flags = flags | ScopeEntryConst
        }
        // 19.2.1.3. Function-scope var bindings may be redeclared. A
        // formal in a separate parameter environment is a lexical barrier.
        if dec.kind == prism.DeclKind.Let || dec.kind == prism.DeclKind.Class || dec.kind == prism.DeclKind.Const ||
            dec.kind == prism.DeclKind.Using || dec.kind == prism.DeclKind.AwaitUsing ||
            (dec.kind == prism.DeclKind.Param && !self.br.has_simple_params) ||
            (dec.kind == prism.DeclKind.Function && sid != self.VarScope()) {
            flags = flags | ScopeEntryBlocksVar
        }
        try payload.Push(flags)
        count += 1
    }
    if count == 0 {
        return NoReg
    }
    k := try self.cb.consts.AddScopeDesc(count, payload.Items())
    env := self.lay.dynenv_reg
    var outer := env
    var save := saved_parent
    if saved_parent != NoReg {
        outer = saved_parent
    } else if sid != 0 && sid != self.VarScope() {
        save = try self.Temp()
        try self.Move(save, env)
        outer = save
        try self.PushCtx(CtxKind.DynScope, save, NoReg)
    }
    try self.E4(ops.Op.PushStaticScope, OpReg(env), OpRegRun(first, count), OpReg(outer), OpConst(k))
    return save
}

// The variable scope: 1 for a function with a non-simple parameter list, else 0.
FnGen.VarScope(&self): u32 {
    if self.br.kind != prism.FunctionKind.Script && !self.br.has_simple_params {
        return 1
    }
    return 0
}

// Leaves the current scope for `parent`, restoring the outer DynEnv entry `save` it pushed.
FnGen.CloseScope(mut self, parent: u32, save: u32): GenError!void {
    if save != NoReg {
        try self.Move(self.lay.dynenv_reg, save)
        try self.CloseUnwindCtx()
        self.Free(save)
    }
    self.cur_scope = parent
}

// Makes the closure of body `child` in `dst` (CreateClosure), with the child's code record
// already made (gen.mk). Every parent register the child captures by value is now captured: a
// later write to it would violate the write-before-capture invariant.
FnGen.Closure(mut self, child: u32, dst: u32): GenError!void {
    c := int(child)
    if c >= self.fn_index.Len() {
        fail GenInternal(pos: self.pos)
    }
    k := try self.cb.consts.AddFunction(self.fn_index[c])
    try self.S2(ops.Op.CreateClosure, OpReg(dst), OpConst(k))
    self.MarkValueCaptured(child)
}

// Marks parent registers captured by value by `child` so subsequent writes fail assertions in checked builds.
FnGen.MarkValueCaptured(mut self, child: u32) {
    c := int(child)
    if c >= self.unit.scopes.Len() {
        return
    }
    for ce in self.unit.scopes[c].captures {
        if ce.is_synthetic || !ce.by_value || ce.src_kind != prism.CaptureSourceKind.ParentRegister {
            continue
        }
        if int(ce.src_index) < self.lay.reg_decl.Len() && self.lay.reg_decl[int(ce.src_index)] != NoReg {
            self.captured[int(self.lay.reg_decl[int(ce.src_index)])] = true
        }
    }
}
