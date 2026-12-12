// Why: function, script, and module prologues must instantiate parameters, arguments objects, lexical
// bindings, and metadata per ECMAScript rules.
//
// What: ArgsUnmapped, ArgsMapped, GlobalDeclVar, GlobalDeclFunction, GlobalDeclLet, GlobalDeclConst,
// and FnGen body prologue/epilogue methods.
//
// How: emits CoerceThis/BindThis, CreateArguments/CreateRest, complex parameter initialization with
// TDZ tracking, GlobalDecls, and the debugger/verifier names table.

import prism
import spectrum.ops

/// CreateArgs's `mode` immediate: an unmapped arguments object (10.4.4.6).
export const ArgsUnmapped: i32 = 0
/// CreateArgs's `mode` immediate: a mapped arguments object over the parameter cells (10.4.4.7).
export const ArgsMapped: i32 = 1

/// A GlobalDecls entry's kind byte: a `var` binding (16.1.7 step 17).
export const GlobalDeclVar: u8 = 0
/// A GlobalDecls entry's kind byte: a function declaration (16.1.7 step 16).
export const GlobalDeclFunction: u8 = 1
/// A GlobalDecls entry's kind byte: a `let` binding of the script scope, created in its TDZ (16.1.7
/// step 15.b.ii; 01 EX8), which InitGlobalLexical initializes.
export const GlobalDeclLet: u8 = 2
/// A GlobalDecls entry's kind byte: a `const` binding of the script scope, created immutable in its
/// TDZ (16.1.7 step 15.b.i), which InitGlobalLexical initializes.
export const GlobalDeclConst: u8 = 3

// Emits the whole body, then fixes the record's header and its `names` table.
FnGen.EmitBody(mut self): GenError!void {
    br := self.br
    is_gen := IsGeneratorKind(br.kind)
    is_async_fn := IsAsyncFnKind(br.kind)
    // CoerceThis is the first instruction of a sloppy non-arrow function that reads `this`.
    if self.uses_this && !br.strict && br.kind != prism.FunctionKind.Script && br.kind != prism.FunctionKind.Module && br.kind != prism.FunctionKind.Eval {
        try self.E0(ops.Op.CoerceThis)
    }
    try self.InitDynEnv()
    try self.PushFunctionNameEntry()
    if self.lay.new_target_reg != NoReg {
        try self.E1(ops.Op.LdNewTarget, OpReg(self.lay.new_target_reg))
    }
    if self.lay.derived_this_cell != NoReg && br.kind != prism.FunctionKind.Eval {
        try self.E1(ops.Op.LdHole, OpReg(self.lay.hole_reg))
        try self.cb.MarkTdzReg(Trunc[u16](self.lay.hole_reg - self.lay.params - 1))
        try self.E2(ops.Op.NewCell, OpReg(self.lay.derived_this_cell), OpReg(self.lay.hole_reg))
    }
    // ECMA-262 27.7.5.1: async functions/arrows/methods open their promise + outer catch before
    // parameter evaluation so default-parameter throws reject the returned promise.
    var async_frame: ?AsyncTryFrame = none
    if is_async_fn && !is_gen {
        try self.E1(ops.Op.GenStart, OpReg(self.lay.gen_reg))
        async_frame = some(try self.BeginAsyncBody())
    }
    stmts := ProgramItems(br)
    if br.kind == prism.FunctionKind.Script {
        try self.EnterRootScope(prism.ScopeKind.Global)
        // 16.1.7: the globals exist before the functions' values are stored in them.
        try self.DeclareGlobals()
        try self.HoistFunctions(0, stmts)
    } else if br.kind == prism.FunctionKind.Module {
        try self.EnterRootScope(prism.ScopeKind.Module)
        // Function bindings are visible throughout a cycle before any module
        // body executes. Only a dynamic environment can cross this boundary
        // in a frame register. All module bindings live in the module record.
        try self.HoistFunctions(0, stmts)
        env_reg := if self.lay.dynenv_reg == NoReg { u32(0) } else { self.lay.dynenv_reg }
        try self.E1(ops.Op.ModuleBody, OpReg(env_reg))
    } else if br.kind == prism.FunctionKind.StaticBlock {
        try self.EnterRootScope(prism.ScopeKind.StaticBlock)
        try self.HoistFunctions(0, stmts)
    } else if br.kind == prism.FunctionKind.ClassFieldInit {
        try self.EnterRootScope(prism.ScopeKind.Block)
        if (self.lay.priv_field_cap != NoCap || br.name_atom == prism.NoAtom) && stmts.Len() == 1 {
            rn := br.nodes[int(stmts[0])]
            if rn.kind == prism.NodeKind.ReturnStmt && rn.a != 0 {
                self.pos = rn.pos
                v := if br.name_atom == prism.NoAtom { try self.NamedValue(rn.a, 1) } else { try self.Expr(rn.a, none) }
                if self.lay.priv_field_cap != NoCap {
                    try self.S3(ops.Op.DefinePrivate, OpReg(0), OpCapture(Trunc[u32](self.lay.priv_field_cap)), OpReg(v.reg))
                }
                try self.E1(ops.Op.Return, OpReg(v.reg))
                self.Release(v)
                try self.FinishHeader()
                return
            }
        }
    } else if br.has_simple_params {
        try self.BindSimpleParams()
        try self.CreateArguments()
        try self.PushEvalVars()
        try self.EnterRootScope(prism.ScopeKind.Function)
        try self.HoistFunctions(0, stmts)
    } else {
        // 10.2.11 steps 20-26. Sloppy parameter eval creates variables in
        // the callee environment, outside the formals and own arguments.
        // A captured arguments binding of an arrow is even farther out.
        if !br.kind.IsArrow() {
            try self.PushEvalVars()
        }
        try self.CreateArguments()
        if br.kind.IsArrow() {
            try self.PushEvalVars()
        }
        try self.EnterRootScope(prism.ScopeKind.Parameter)
        try self.BindFormals()
        try self.PushEvalVars()
        // 10.2.11 step 28: a separate variable scope; each var named like a parameter starts
        // with the parameter's value.
        sid := try self.OpenVarScope()
        _ = try self.EnterScope(sid, stmts)
        try self.CopyParamsToVars(sid)
    }
    // ECMA-262 15.5.5 / 15.6.5: generator and async generator parameters bind synchronously before
    // GenStart + initial suspend; async generators wrap initial suspend + body in outer AsyncThrow.
    if is_gen {
        try self.E1(ops.Op.GenStart, OpReg(self.lay.gen_reg))
        if is_async_fn {
            async_frame = some(try self.BeginAsyncBody())
        }
        try self.EmitGeneratorInitialSuspend()
    }
    try self.EmitStmtList(stmts)
    try self.EmitEpilogue()
    if af := async_frame {
        try self.EndAsyncBody(af)
    }
    try self.FinishHeader()
}

// The statements of a body's Program node.
ProgramItems(br: &prism.BodyRecord): []u32 from br {
    prog := br.nodes[0]
    span := int(prog.a)
    cnt := int(br.extra[span])
    return br.extra[span + 1..span + 1 + cnt]
}

// A sloppy function can acquire var bindings at run time through direct
// eval. The eval body itself shares its caller's variable environment.
FnGen.PushEvalVars(mut self): GenError!void {
    if self.bs.needs_eval_vars && !self.br.strict && self.lay.dynenv_reg != NoReg && self.br.kind != prism.FunctionKind.Eval {
        env := self.lay.dynenv_reg
        try self.E2(ops.Op.PushEvalScope, OpReg(env), OpReg(env))
    }
}

// Sloppy eval receives the caller's lexical chain as its first parameter.
// Hoisting targets its variable environment, bypassing inner with records.
FnGen.InitEvalFunction(mut self, atom: u32, v: u32): GenError!void {
    try self.S3(ops.Op.InitEvalFunction, OpReg(1), try self.AtomK(atom), OpReg(v))
}

// The `dynenv` register's initial value: the parent's chain this closure captured, or
// undefined at the boundary of the chain.
FnGen.InitDynEnv(mut self): GenError!void {
    r := self.lay.dynenv_reg
    if r == NoReg {
        return
    }
    if self.br.kind == prism.FunctionKind.Eval {
        // Direct/indirect eval receives the caller's DynEnv (or undefined) in parameter register 1.
        try self.E2(ops.Op.Mov, OpReg(r), OpReg(1))
        return
    }
    if self.lay.dynenv_cap != NoCap {
        try self.E2(ops.Op.LdCapture, OpReg(r), OpCapture(Trunc[u32](self.lay.dynenv_cap)))
    } else {
        try self.E1(ops.Op.LdUndef, OpReg(r))
    }
}

// A simple parameter list: formal k is already in register k + 1; a parameter that is a
// cell (captured and written, or aliased by a mapped `arguments`) gets its cell now.
FnGen.BindSimpleParams(mut self): GenError!void {
    br := self.br
    if br.params_node == 0 {
        return
    }
    pn := br.nodes[int(br.params_node)]
    for k in 0..int(pn.b) {
        el := br.nodes[int(br.extra[int(pn.a) + k])]
        d := try FindParamDecl(self.bs, &self.lay.decl_index, el.a, el.pos)
        if self.bs.decls[d].storage == prism.BindingStorage.Cell {
            try self.E2(ops.Op.NewCell, OpReg(self.lay.decl_reg[d]), OpReg(Trunc[u32](k) + 1))
        }
        self.inited[d] = true
    }
}

// 10.2.11 step 22: the arguments object, mapped for a sloppy simple list (its parameters are
// then cells), else unmapped; then, in a body with a `dynenv` chain, its static entry.
FnGen.CreateArguments(mut self): GenError!void {
    r := self.lay.args_reg
    if r != NoReg {
        mode := if self.bs.args_mode == prism.ArgumentsMode.Mapped { ArgsMapped } else { ArgsUnmapped }
        run := try self.ArgumentCells(mode)
        try self.E3(ops.Op.CreateArgs, OpReg(r), OpImm(mode), run)
        try self.FreeRun(run)
        if !self.br.kind.IsArrow() && self.lay.args_cell != NoReg {
            try self.E2(ops.Op.NewCell, OpReg(self.lay.args_cell), OpReg(r))
        }
    }
    try self.PushArgumentsEntry()
}

// ECMA-262 10.4.4.7 (sec-createmappedargumentsobject), steps 17–19: only the last
// occurrence of each formal maps, even if that occurrence received no argument.
FnGen.ArgumentCells(mut self, mode: i32): GenError!Operand {
    start := self.temp_base + self.temp_top
    br := self.br
    if mode != ArgsMapped || br.params_node == 0 {
        return OpRegRun(start, 0)
    }
    pn := br.nodes[int(br.params_node)]
    var seen := Map[u32, bool].New(self.a)
    for _ in 0..int(pn.b) {
        _ = try self.Temp()
    }
    for i in 0..int(pn.b) {
        k := pn.b - 1 - Trunc[u32](i)
        el := br.nodes[int(br.extra[int(pn.a + k)])]
        dst := start + k
        if seen.Has(&el.a) {
            try self.E1(ops.Op.LdUndef, OpReg(dst))
        } else {
            try seen.Set(el.a, true)
            d := try FindParamDecl(self.bs, &self.lay.decl_index, el.a, el.pos)
            try self.Move(dst, self.lay.decl_reg[d])
        }
    }
    return OpRegRun(start, pn.b)
}

// The `arguments` binding of a body with a `dynenv` chain (args_cell, gen_plan.mk): a cell
// holding the object, its own (or, for an arrow that starts the chain, its captured one), in a
// static entry under every `with` entry of the body, so a name lookup through `with (o)` finds
// `o.arguments` first and this binding after it (9.1.1.2.1, 10.2.11 step 22.f). The payload is
// ScopeDesc's (PushStaticScope). An own parameter-scope binding blocks eval var hoisting.
FnGen.PushArgumentsEntry(mut self): GenError!void {
    c := self.lay.args_cell
    if c == NoReg || self.lay.dynenv_reg == NoReg {
        return
    }
    if self.br.kind.IsArrow() {
        t := try self.Temp()
        cap_idx := Trunc[u32](self.lay.args_cap)
        is_cell := int(cap_idx) < self.lay.caps.Len() && self.lay.caps[int(cap_idx)].kind == CaptureKind.Cell
        op := if is_cell { ops.Op.LdCell } else { ops.Op.LdCapture }
        try self.E2(op, OpReg(t), OpCapture(cap_idx))
        try self.E2(ops.Op.NewCell, OpReg(c), OpReg(t))
        self.Free(t)
    }
    var payload := List[u8].New(self.a)
    try PushU32LE(mut payload, self.map.Of(self.atoms.arguments))
    blocks := !self.br.kind.IsArrow() && !self.br.has_simple_params
    try payload.Push(if blocks { ScopeEntryBlocksVar } else { 0 })
    k := try self.cb.consts.AddScopeDesc(1, payload.Items())
    env := self.lay.dynenv_reg
    try self.E4(ops.Op.PushStaticScope, OpReg(env), OpRegRun(c, 1), OpReg(env), OpConst(k))
}

// A non-simple list (10.2.11 step 26, IteratorBindingInitialization over the formals): each
// formal binds its pattern from its argument register, a default applying to undefined, a rest
// element collecting the arguments from its position on (CreateRest's immediate).
FnGen.BindFormals(mut self): GenError!void {
    // Each formal is in its TDZ until bound (10.2.11 steps 21, 26). Prism marks the formals an
    // element can read before they are bound, so a default reading a later formal is checked and
    // throws; the others get no hole and no check.
    br := self.br
    pn := br.nodes[int(br.params_node)]
    for k in 0..int(pn.b) {
        el_idx := br.extra[int(pn.a) + k]
        el := br.nodes[int(el_idx)]
        src := Trunc[u32](k) + 1
        self.pos = el.pos
        if el.kind == prism.NodeKind.RestElement {
            try self.E2(ops.Op.CreateRest, OpReg(src), OpImm(Trunc[i32](k)))
            try self.BindPattern(el.a, src, BindMode.Init)
        } else {
            try self.BindPattern(el_idx, src, BindMode.Init)
        }
    }
}

// 10.2.11 step 28.f.i.4: each var of the variable scope named like a parameter starts with it.
FnGen.CopyParamsToVars(mut self, var_scope: u32): GenError!void {
    s := int(var_scope)
    for k in int(self.lay.scope_start[s])..int(self.lay.scope_start[s + 1]) {
        d := int(self.lay.scope_decls[k])
        dec := &self.bs.decls[d]
        if dec.kind != prism.DeclKind.Var {
            continue
        }
        pd := self.DeclIn(0, dec.name_atom) else {
            continue
        }
        from := try self.PlaceOfLocalDecl(pd, dec.decl_pos)
        to := try self.PlaceOfLocalDecl(d, dec.decl_pos)
        v := try self.Load(&from, none)
        try self.Init(&to, v.reg)
        self.Release(v)
    }
}

// 16.1.7 GlobalDeclarationInstantiation: one DeclareGlobals naming every top-level var, function,
// `let` and `const`, which steps 5 to 17 check and create at run time. The payload: per entry its
// atom (u32) and kind (GlobalDeclKind).
FnGen.DeclareGlobals(mut self): GenError!void {
    var payload := List[u8].New(self.a)
    var count: u32 = 0
    for d in 0..self.bs.decls.Len() {
        dec := &self.bs.decls[d]
        if dec.storage != prism.BindingStorage.Global {
            continue
        }
        try PushU32LE(mut payload, self.map.Of(dec.name_atom))
        try payload.Push(GlobalDeclKind(dec.kind))
        count += 1
    }
    if count == 0 {
        return
    }
    k := try self.cb.consts.AddGlobalDecls(count, payload.Items())
    try self.E1(ops.Op.DeclareGlobals, OpConst(k))
}

// The GlobalDecls kind byte of a top-level declaration of `kind` (a var unless it is a function,
// `let` or `const`; InitScope refuses the others).
GlobalDeclKind(kind: prism.DeclKind): u8 {
    return match kind {
        .Function { GlobalDeclFunction }
        .Let | .Class | .SharedStruct { GlobalDeclLet }
        .Const | .Using | .AwaitUsing { GlobalDeclConst }
        _ { GlobalDeclVar }
    }
}

// The epilogue: a script returns its completion value (16.1.6 ScriptEvaluation).
// Derived constructors resolve an undefined result after the body exits (10.2.2).
// Async functions/generators emit `AsyncReturn`,
// any other function or module returns undefined; a `return` that unwound contexts arrives at
// `ret_label` with its value in `ret_reg` (gen_control.mk).
FnGen.EmitEpilogue(mut self): GenError!void {
    ret_op := if IsAsyncFnKind(self.br.kind) { ops.Op.AsyncReturn } else { ops.Op.Return }
    if self.lay.completion_reg != NoReg {
        try self.E1(ops.Op.Return, OpReg(self.lay.completion_reg))
    } else {
        t := try self.Temp()
        try self.E1(ops.Op.LdUndef, OpReg(t))
        try self.E1(ret_op, OpReg(t))
        self.Free(t)
    }
    if l := self.ret_label {
        try self.Bind(l)
        try self.E1(ret_op, OpReg(self.lay.ret_reg))
    }
}

// The header: kind flags, registers, `length`, name and source span, and the `names`
// table: per binding of a register or cell and per named capture, its atom, place and index
// table mapping every binding to its atom, place, and index.
FnGen.FinishHeader(mut self): GenError!void {
    br := self.br
    var flags: u16 = 0
    if br.strict {
        flags = flags | FlagStrict
    }
    if self.uses_this {
        flags = flags | FlagUsesThis
    }
    if self.bs.args_mode == prism.ArgumentsMode.Mapped && self.lay.args_reg != NoReg {
        flags = flags | FlagArgsMapped
    } else if self.lay.args_reg != NoReg {
        flags = flags | FlagArgsUnmapped
    }
    if br.has_direct_eval {
        flags = flags | FlagHasDirectEval
    }
    if self.lay.dynenv_reg != NoReg || self.resolves_global {
        flags = flags | FlagUsesDynEnv
    }
    if br.needs_home_object || br.uses_super_prop || self.bs.captures_super {
        flags = flags | FlagNeedsHomeObject
    }
    if br.allow_new_target && (br.has_direct_eval || br.uses_super_call) {
        flags = flags | FlagEvalNewTarget
    }
    if br.allow_super_prop {
        flags = flags | FlagEvalSuperProperty
    }
    if br.allow_super_call {
        flags = flags | FlagEvalSuperCall
    }
    if br.forbids_arguments {
        flags = flags | FlagFieldContext
    }
    if self.lay.derived_this_cell != NoReg || NeedsLexicalReceiver(br) {
        flags = flags | FlagLexicalThis
    }
    if br.has_simple_params {
        flags = flags | FlagSimpleParams
    }
    if self.isolated {
        flags = flags | FlagIsolated
    } else if self.in_module_unit && br.kind != prism.FunctionKind.Module {
        flags = flags | FlagInModule
    }
    self.cb.SetFlags(flags)
    regs := self.lay.locals + self.temp_max
    if 8 + self.lay.params + regs >= Trunc[u32](MaxFrameCells) {
        fail FrameLimitExceeded
    }
    self.cb.SetRegisters(Trunc[u16](self.lay.locals), Trunc[u16](regs))
    try self.FinishSuspends()
    self.cb.SetLength(br.length_count)
    // A constructor's [[SourceText]] is the entire class definition.
    if br.kind == prism.FunctionKind.ClassConstructor || br.kind == prism.FunctionKind.DerivedConstructor {
        cls := &self.unit.classes[int(br.enclosing_class_idx)]
        self.cb.SetMetadata(self.NameAtom(), cls.start_pos, cls.end_pos - cls.start_pos)
    } else {
        self.cb.SetMetadata(self.NameAtom(), br.start_pos, br.end_pos - br.start_pos)
    }
    for i in 0..self.lay.caps.Len() {
        ce := self.lay.caps[i]
        cap := try self.cb.AddCapture(ce.kind, ce.src_kind, ce.index)
        if self.lay.cap_tdz[i] {
            try self.cb.MarkTdzCapture(cap)
        }
    }
    for ic in self.import_caps.Items() {
        _ = try self.cb.AddCapture(CaptureKind.ImportCell, CaptureSrc.ImportCell, ic.const_idx)
    }
    try self.AddNames()
}

// The function's name atom: its own, or the one NamedEvaluation gives an anonymous function
// (gen_plan.mk's InferNames).
// The agent's atom, of the unit's AtomMap.
FnGen.NameAtom(&self): u32 {
    if self.br.name_atom != prism.NoAtom {
        return self.map.Of(self.br.name_atom)
    }
    return self.map.Of(self.inferred_name)
}

// The `names` field (03 2.1, 01 CL8): every declaration with a register or a cell, the
// `arguments` object when no declaration holds it (its chain cell, or its hidden register), then
// every capture with a name; each marked TDZ-capable when its binding has a TDZ, and immutable when it is
// `const`, `using` or an import. Every cell register is named, so the verifier can type cell
// operands by `names`.
FnGen.AddNames(mut self): GenError!void {
    var n: u32 = 0
    var args_declared := self.lay.args_decl >= 0
    for d in 0..self.bs.decls.Len() {
        reg := self.lay.decl_reg[d]
        if reg == NoReg {
            continue
        }
        dec := &self.bs.decls[d]
        args_declared = args_declared || reg == self.lay.args_reg
        place := if dec.storage == prism.BindingStorage.Cell { NamePlace.Cell } else { NamePlace.Reg }
        try self.AddName(mut n, dec.name_atom, place, reg, dec.has_tdz, IsImmutableDeclKind(dec.kind))
    }
    if self.lay.args_cell != NoReg {
        try self.AddName(mut n, self.atoms.arguments, NamePlace.Cell, self.lay.args_cell, false, false)
    } else if self.lay.args_reg != NoReg && !args_declared {
        try self.AddName(mut n, self.atoms.arguments, NamePlace.Reg, self.lay.args_reg, false, false)
    }
    caps := self.bs.captures
    for i in 0..caps.Len() {
        if !caps[i].is_synthetic && caps[i].name_atom != prism.NoAtom {
            is_const := i < self.lay.cap_const.Len() && self.lay.cap_const[i]
            try self.AddName(mut n, caps[i].name_atom, NamePlace.Capture, Trunc[u32](i), self.lay.cap_tdz[i], is_const)
        }
    }
    if self.br.has_direct_eval {
        for pc in self.lay.priv_caps {
            owner := ResolvePrivateDeclClass(self.unit, self.br.enclosing_class_idx, pc.atom) else { continue }
            if owner == pc.class_id {
                try self.AddName(mut n, pc.atom, NamePlace.Private, pc.cap_index, false, true)
            }
        }
    }
    // Eval and SuperCall obtain these bindings in constant time from the
    // tail of the name table, without duplicating or reordering captures.
    if self.lay.derived_this_cell != NoReg {
        try self.AddName(mut n, self.atoms.this_atom, NamePlace.Cell, self.lay.derived_this_cell, true, false)
    } else if NeedsLexicalReceiver(self.br) {
        if self.br.allow_new_target && (self.br.has_direct_eval || self.br.uses_super_call) {
            if self.lay.new_target_cap == NoCap {
                fail GenInternal(pos: self.br.start_pos)
            }
            try self.AddName(mut n, self.atoms.target_atom, NamePlace.Capture, Trunc[u32](self.lay.new_target_cap), false, true)
        }
        if self.lay.this_cap == NoCap {
            fail GenInternal(pos: self.br.start_pos)
        }
        try self.AddName(mut n, self.atoms.this_atom, NamePlace.Capture, Trunc[u32](self.lay.this_cap), self.bs.captures_derived_this, false)
    }
}

NeedsLexicalReceiver(br: &prism.BodyRecord): bool {
    return br.kind.IsArrow() && (br.has_direct_eval || br.uses_super_call || br.uses_super_prop)
}

// Adds `names` entry `n` for Prism atom `atom` (the agent's, of the unit's AtomMap) and counts it.
FnGen.AddName(mut self, n: mut u32, atom: u32, place: NamePlace, index: u32, tdz: bool, is_const: bool): GenError!void {
    try self.cb.AddName(self.map.Of(atom), place, index)
    if tdz {
        try self.cb.MarkTdzName(*n)
    }
    if is_const {
        try self.cb.MarkConstName(*n)
    }
    *n += 1
}
