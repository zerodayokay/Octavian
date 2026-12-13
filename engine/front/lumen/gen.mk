// Why: parsed JavaScript and TypeScript ASTs must be compiled into verified Lumen bytecode across
// scripts, modules, and isolated functions.
//
// What: GenError, RecordSink, TrustedSink, ImportBindingMapEntry, CompiledMod,
// GenerateScript, GenerateScriptWith, GenerateModule, GenerateModuleWith, and GenerateIsolatedWith.
//
// How: pre-plans body order and register layouts via UnitPlan, compiles bodies children-first so
// Function constants name existing indices, and enforces a native stack reserve guard during AST
// recursion.

import oct_heap.trusted
import prism
import std.build

/// `GenerateIsolatedWith` rejected a function that violates import-cell isolation rules or references an unmapped import.
export error IsolatedRejected(pos: u32)
/// The generator's recursion would cross the native stack reserve (RangeError).
export error GenStackOverflow(pos: u32)
/// Prism's scope results disagree with the tree at `pos`: an engine bug, never an input's fault.
export error GenInternal(pos: u32)

/// Everything the generator can fail with.
export type GenError = IsolatedRejected | GenStackOverflow | GenInternal | LumenError

/// A compiler-generated record with no parsed body to recompile in isolation.
export const NoSourceBody: u32 = 0xFFFF_FFFF

/// Where the generator hands each code record it makes: the sink creates the
/// record's function, its function entry and function state record at one index, and returns that
/// index, which the parent's `Function` constant names. The engine's sink is TrustedSink; tests
/// keep the records.
export interface RecordSink {
    /// Make the function and return its index. The source body ID comes
    /// from Prism, or is NoSourceBody for a synthetic constructor.
    Make(mut self, rec: &CodeRecord, body_id: u32): LumenError!u32
}

/// The engine's sink: each record's function is made by MakeFunction, with its function state
/// record remaining unverified until the verifier publishes it.
export view struct TrustedSink {
    /// The cluster's code table, which holds the function entries and their state records.
    export code_table: mut trusted.CodeTable
    /// The cluster's trusted space, which holds each record's image.
    export store: &trusted.ClusterTrustedAlloc
    /// The arena each image is written in before it is copied to `store`.
    export a: &Arena
}

impl RecordSink for TrustedSink {
    Make(mut self, rec: &CodeRecord, body_id: u32): LumenError!u32 {
        return try MakeFunction(mut *self.code_table, self.store, self.a, rec)
    }
}

// Native stack headroom kept free during AST recursion, matching Prism's parser default.
const GenStackReserve: uint = 65536

/// Compiles a parsed script: every body of `unit`, children first, each code record
/// handed to `sink` as it is made, naming Prism's atom ids (IdentityAtoms). Returns the function index of the script
/// body.
export GenerateScript[S: RecordSink](a: &Arena, unit: &prism.ParseUnit, sink: mut S): GenError!u32 {
    empty := try a.Slice[u32](0)
    map := IdentityAtoms(empty[..])
    return try GenerateScriptWith(a, unit, sink, &map)
}

/// Mapping from a module's local import binding atom to its `(module_id, export_index)` indirection key.
export struct ImportBindingMapEntry {
    export local_atom: u32
    export module_id: u32
    export export_index: u32
}

struct ImportCapEntry {
    module_id: u32
    export_index: u32
    name_atom: u32
    const_idx: u32
}

/// Compiles a parsed ES module (ECMA-262 16.2) naming Prism's atom ids (IdentityAtoms).
export GenerateModule[S: RecordSink](a: &Arena, unit: &prism.ParseUnit, sink: mut S): GenError!CompiledModule from a {
    empty := try a.Slice[u32](0)
    map := IdentityAtoms(empty[..])
    return try GenerateModuleWith(a, unit, sink, &map)
}

/// Compiles a parsed ES module whose images name the agent's atoms of `map`, returning the root
/// module body's function index and its full static module metadata (requests, imports, exports,
/// dense module-variable descriptors, and top-level `await` flag).
export GenerateModuleWith[S: RecordSink](a: &Arena, unit: &prism.ParseUnit, sink: mut S, map: &AtomMap): GenError!CompiledModule from a {
    n := unit.bodies.Len()
    if n == 0 || unit.scopes.Len() != n || unit.bodies[0].kind != prism.FunctionKind.Module {
        fail GenInternal(pos: if n > 0 { unit.bodies[0].start_pos } else { 0 })
    }
    atoms := WellKnownAtoms.Of(&unit.atoms)
    mod_plan := try BuildModulePlan(a, unit, map, atoms.default_atom)
    root_fn := try GenerateUnitWith(a, unit, sink, map, atoms, some(&mod_plan))
    return CompiledModule(
        root_fn: root_fn,
        module_var_count: mod_plan.module_var_count,
        has_tla: mod_plan.has_tla,
        requests: mod_plan.requests,
        imports: mod_plan.imports,
        local_exports: mod_plan.local_exports,
        indirect_exports: mod_plan.indirect_exports,
        star_exports: mod_plan.star_exports,
        module_vars: mod_plan.module_vars,
    )
}

/// GenerateScript whose images name the agent's atoms of `map` (gen_atoms.mk), as the engine runs them.
/// Also accepts parsed ES Module units (compiling body 0 as `FunctionKind.Module`).
export GenerateScriptWith[S: RecordSink](a: &Arena, unit: &prism.ParseUnit, sink: mut S, map: &AtomMap): GenError!u32 {
    n := unit.bodies.Len()
    if n == 0 || unit.scopes.Len() != n {
        fail GenInternal(pos: 0)
    }
    atoms := WellKnownAtoms.Of(&unit.atoms)
    if unit.bodies[0].kind == prism.FunctionKind.Module {
        mod_plan := try BuildModulePlan(a, unit, map, atoms.default_atom)
        return try GenerateUnitWith(a, unit, sink, map, atoms, some(&mod_plan))
    }
    return try GenerateUnitWith(a, unit, sink, map, atoms, none)
}

// Shared unit compiler for Script and Module units.
GenerateUnitWith[S: RecordSink](
    a: &Arena,
    unit: &prism.ParseUnit,
    sink: mut S,
    map: &AtomMap,
    atoms: WellKnownAtoms,
    mod_plan: ?&ModulePlan,
): GenError!u32 {
    n := unit.bodies.Len()
    tree := try BuildBodyTree(a, unit.bodies)
    need_this := try ComputeLexicalThis(a, unit.bodies, &tree)
    need_nt := try ComputeLexicalNewTarget(a, unit.bodies, unit.scopes, &tree)
    need_args_cell := try ComputeArgsCell(a, unit.bodies, unit.scopes, &tree, atoms.arguments)
    var class_plans := try BuildClassUnitPlan(a, unit, atoms.constructor)
    // Parents before children: the reverse of the post-order.
    no_u32 := try a.Slice[u32](0)
    no_caps := try a.Slice[CaptureDesc](0)
    no_bools := try a.Slice[bool](0)
    no_pcaps := try a.Slice[PrivateCapPlan](0)
    no_imports: [0]ImportBindingMapEntry = []
    var layouts := try List[FnLayout].WithCapacity(a, n)
    for _ in 0..n {
        try layouts.Push(EmptyLayout(a, no_u32[..], no_caps[..], no_bools[..], no_pcaps[..]))
    }
    in_eval := unit.bodies[0].kind == prism.FunctionKind.Eval
    for i in 0..tree.post.Len() {
        bi := int(tree.post[tree.post.Len() - 1 - i])
        br := &unit.bodies[bi]
        var parent: ?ParentRef = none
        if br.parent_body_id >= 0 {
            pb := int(br.parent_body_id)
            parent = some(ParentRef(layout: &layouts.Items()[pb], bs: &unit.scopes[pb], is_arrow: unit.bodies[pb].kind.IsArrow()))
        }
        lay := try BuildLayoutWith(a, br, &unit.scopes[bi], parent, need_this[bi], need_nt[bi], need_args_cell[bi], atoms.arguments, false, in_eval, mut class_plans, bi)
        layouts.ItemsMut()[bi] = lay
    }
    names := try InferNames(a, unit, mut class_plans)
    // Synthesize default constructors for classes without explicit constructors before compiling bodies.
    for ci in 0..class_plans.classes.Len() {
        if class_plans.classes[ci].ctor_body_id < 0 {
            class_plans.classes[ci].default_ctor_fn = try SynthesizeDefaultCtor(a, unit, map, &class_plans.classes[ci], sink)
        }
    }
    fn_index := try a.Slice[u32](n)
    plan := UnitPlan(
        layouts: layouts.Items(),
        need_this: need_this,
        atoms: atoms,
        inferred: names,
        class_plans: &class_plans,
        guard: prism.StackGuard.New(0, GenStackReserve),
        map: map,
        isolated: false,
        in_subtree: no_bools[..],
        import_map: no_imports[..],
        in_module_unit: mod_plan.IsSome(),
        mod_plan: mod_plan,
    )
    try CompileBodies(a, unit, &plan, tree.post, mut fn_index[..], sink)
    return fn_index[0]
}

/// Compiles function `body_id` (and its nested bodies) in `unit` with `FlagIsolated` and `ImportCell` indirection
/// using ImportCell captures. Refuses any function rejected by `prism.CheckIsolatedBody`.
export GenerateIsolatedWith[S: RecordSink](
    a: &Arena,
    unit: &prism.ParseUnit,
    body_id: u32,
    sink: mut S,
    map: &AtomMap,
    imports: []ImportBindingMapEntry,
): GenError!u32 {
    n := unit.bodies.Len()
    if n == 0 || unit.scopes.Len() != n || int(body_id) >= n {
        fail GenInternal(pos: 0)
    }
    _ = prism.CheckIsolatedBody(a, unit, body_id) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            prism.IsolatedRejected(diag) { fail IsolatedRejected(pos: diag.pos) }
        }
    }
    tree := try BuildBodyTree(a, unit.bodies)
    need_this := try ComputeLexicalThis(a, unit.bodies, &tree)
    need_nt := try ComputeLexicalNewTarget(a, unit.bodies, unit.scopes, &tree)
    atoms := WellKnownAtoms.Of(&unit.atoms)
    need_args_cell := try ComputeArgsCell(a, unit.bodies, unit.scopes, &tree, atoms.arguments)
    var class_plans := try BuildClassUnitPlan(a, unit, atoms.constructor)
    in_sub := try a.Slice[bool](n)
    for i in 0..n {
        in_sub[i] = false
    }
    in_sub[int(body_id)] = true
    for i in 0..tree.post.Len() {
        bi := int(tree.post[tree.post.Len() - 1 - i])
        pb := unit.bodies[bi].parent_body_id
        if pb >= 0 && in_sub[int(pb)] {
            in_sub[bi] = true
        }
    }
    no_u32 := try a.Slice[u32](0)
    no_caps := try a.Slice[CaptureDesc](0)
    no_bools := try a.Slice[bool](0)
    no_pcaps := try a.Slice[PrivateCapPlan](0)
    var layouts := try List[FnLayout].WithCapacity(a, n)
    for _ in 0..n {
        try layouts.Push(EmptyLayout(a, no_u32[..], no_caps[..], no_bools[..], no_pcaps[..]))
    }
    for i in 0..tree.post.Len() {
        bi := int(tree.post[tree.post.Len() - 1 - i])
        if !in_sub[bi] {
            continue
        }
        br := &unit.bodies[bi]
        var parent: ?ParentRef = none
        if bi != int(body_id) && br.parent_body_id >= 0 {
            pb := int(br.parent_body_id)
            parent = some(ParentRef(layout: &layouts.Items()[pb], bs: &unit.scopes[pb], is_arrow: unit.bodies[pb].kind.IsArrow()))
        }
        lay := try BuildLayoutWith(a, br, &unit.scopes[bi], parent, need_this[bi], need_nt[bi], need_args_cell[bi], atoms.arguments, bi == int(body_id), false, mut class_plans, bi)
        layouts.ItemsMut()[bi] = lay
    }
    names := try InferNames(a, unit, mut class_plans)
    fn_index := try a.Slice[u32](n)
    for i in 0..n {
        fn_index[i] = 0
    }
    plan := UnitPlan(
        layouts: layouts.Items(),
        need_this: need_this,
        atoms: atoms,
        inferred: names,
        class_plans: &class_plans,
        guard: prism.StackGuard.New(0, GenStackReserve),
        map: map,
        isolated: true,
        in_subtree: in_sub[..],
        import_map: imports,
        in_module_unit: false,
        mod_plan: none,
    )
    try CompileBodies(a, unit, &plan, tree.post, mut fn_index[..], sink)
    return fn_index[int(body_id)]
}

// What every body of a unit is compiled against, decided before the first one (gen_plan.mk).
view struct UnitPlan {
    layouts: []FnLayout
    need_this: []bool
    atoms: WellKnownAtoms
    // Per body, the name NamedEvaluation gives it.
    inferred: []u32
    class_plans: &ClassUnitPlan
    guard: prism.StackGuard
    // The agent's atoms the images name (gen_atoms.mk).
    map: &AtomMap
    // True when compiling an isolated function subtree.
    isolated: bool
    in_subtree: []bool
    import_map: []ImportBindingMapEntry
    // True when compiling an ES Module unit (nested bodies receive `FlagInModule`).
    in_module_unit: bool
    mod_plan: ?&ModulePlan
}

// A layout placeholder before a body's own is built.
EmptyLayout(a: &Arena, no_u32: []u32, no_caps: []CaptureDesc, no_bools: []bool, no_pcaps: []PrivateCapPlan): FnLayout from a, no_u32, no_caps, no_bools, no_pcaps {
    return FnLayout(
        params: 0,
        locals: 0,
        decl_reg: no_u32,
        reg_decl: no_u32,
        cell_decl: no_u32,
        scope_start: no_u32,
        scope_decls: no_u32,
        decl_index: Map[u64, u32].New(a),
        caps: no_caps,
        cap_tdz: no_bools,
        cap_const: no_bools,
        cell_base: 0,
        cell_tdz: no_bools,
        this_cap: NoCap,
        args_cap: NoCap,
        new_target_cap: NoCap,
        dynenv_cap: NoCap,
        args_reg: NoReg,
        args_decl: -1,
        args_cell: NoReg,
        new_target_reg: NoReg,
        derived_this_cell: NoReg,
        dynenv_reg: NoReg,
        hole_reg: NoReg,
        ret_reg: NoReg,
        completion_reg: NoReg,
        gen_reg: NoReg,
        priv_caps: no_pcaps,
        priv_field_cap: NoCap,
    )
}

// Parents need a child's published index and layout. The emitter's labels,
// fixups, registers and bytecode builder are dead as soon as Make returns.
// Keep one scratch arena for the whole walk, including an isolated subtree.
CompileBodies[S: RecordSink](
    a: &Arena,
    unit: &prism.ParseUnit,
    plan: &UnitPlan,
    post: []u32,
    fn_index: mut []u32,
    sink: mut S,
): GenError!void {
    if post.Len() == 1 {
        fn_index[0] = try CompileBody(a, unit, plan, fn_index[..], 0, sink)
        return
    }
    var body := try a.Sub()
    defer body.Free()
    for b in post {
        bi := int(b)
        if plan.isolated && !plan.in_subtree[bi] {
            continue
        }
        fn_index[bi] = try CompileBody(&body, unit, plan, fn_index[..], bi, sink)
        body.Reset()
    }
}

// Compiles body `bi` and hands its record to `sink`: the one place a code record is made with
// its function state record.
CompileBody[S: RecordSink](a: &Arena, unit: &prism.ParseUnit, plan: &UnitPlan, fn_index: []u32, bi: int, sink: mut S): GenError!u32 {
    var fg := try FnGen.New(a, unit, plan, fn_index, bi)
    try fg.EmitBody()
    rec := try fg.cb.Build()
    return try sink.Make(&rec, Trunc[u32](bi))
}

// Atoms the generator recognises by name (Prism's atom ids).
struct WellKnownAtoms {
    arguments: u32
    undefined: u32
    constructor: u32
    prototype: u32
    this_atom: u32
    target_atom: u32
    next: u32
    throw_atom: u32
    return_atom: u32
    done: u32
    value: u32
    default_atom: u32
}

// Looks the names up; an atom the source never uses is NoAtom and matches nothing.
WellKnownAtoms.Of(t: &prism.AtomTable): WellKnownAtoms {
    return WellKnownAtoms(
        arguments: t.Lookup("arguments"),
        undefined: t.Lookup("undefined"),
        constructor: t.Lookup("constructor"),
        prototype: t.Lookup("prototype"),
        this_atom: t.Lookup("this"),
        target_atom: t.Lookup("new.target"),
        next: t.Lookup("next"),
        throw_atom: t.Lookup("throw"),
        return_atom: t.Lookup("return"),
        done: t.Lookup("done"),
        value: t.Lookup("value"),
        default_atom: t.Lookup("default"),
    )
}

// A value in a register: a binding's own register, or a temporary the holder must release.
struct Val {
    reg: u32
    temp: bool
}

// One function's generation state.
view struct FnGen {
    a: &Arena
    cb: CodeBuilder
    unit: &prism.ParseUnit
    br: &prism.BodyRecord
    bs: &prism.BodyScope
    lay: &FnLayout
    layouts: []FnLayout
    fn_index: []u32
    atoms: WellKnownAtoms
    // The agent's atoms the image names (gen_atoms.mk); `atoms` above are Prism's, for recognising names.
    map: &AtomMap
    // The name NamedEvaluation gives this body if it is an anonymous function (gen_plan.mk).
    inferred_name: u32
    body: int
    // Whether the body binds `this` itself (non-arrow) and reads it, so it is marked `uses this`.
    uses_this: bool
    resolves_global: bool
    // The byte offset of the node being generated, for the source position table.
    pos: u32
    // Temporaries: registers temp_base + [0, temp_top), with peak depth temp_max.
    temp_base: u32
    temp_top: u32
    temp_max: u32
    // The innermost of Prism's scopes open at the node being generated.
    cur_scope: u32
    // Includes the class whose computed element keys we are emitting.
    active_private_class: i32
    // Per declaration: its declaration has run on every path to here (TDZ checks elided).
    inited: mut []bool
    // The innermost open `switch`'s scope (NoReg outside one) and the declarations of it
    // initialized since its last case label, which the next label forgets (SwitchStmt).
    switch_scope: u32
    case_inits: List[u32]
    // Per declaration: a closure has captured it by value since its last write.
    captured: mut []bool
    // Checked builds: per local register, the TDZ declaration of the innermost open scope that
    // holds it, or -1 (Move's LV14 assertion); empty in a release build. `tdz_checked` is the
    // register the instruction just emitted, a CheckTdz, checked, else NoReg.
    tdz_of: mut []i32
    tdz_checked: u32
    // The jump contexts enclosing the current statement (gen_control.mk).
    ctx: List[JumpCtx]
    // The labels of the enclosing labelled statements; [label_start, label_end) are the ones
    // the loop being entered takes (`a: b: while ...`).
    pending_labels: List[u32]
    label_start: u32
    label_end: u32
    // The exit routes of the open unwinding contexts (gen_control.mk), and the next context id.
    routes: List[Route]
    ctx_serial: u32
    // The return label `return` reaches through unwinding contexts, made on first use.
    ret_label: ?LabelId
    // Recursion depth, for the native stack reserve check.
    depth: u32
    guard: prism.StackGuard
    // Isolated-function mode: ImportCell captures and outer-capture-by-value flags.
    isolated: bool
    in_subtree: []bool
    import_map: []ImportBindingMapEntry
    import_caps: List[ImportCapEntry]
    // Unit-wide class & private-name plan.
    class_plans: &ClassUnitPlan
    // Active `using` / `await using` disposal stack register, or NoReg outside a `using` scope.
    using_stack: u32
    // True when this body belongs to an ES Module unit (sets `FlagInModule` on nested functions).
    in_module_unit: bool
    // Module variable plan for ES Module units (none for scripts/isolated functions).
    mod_plan: ?&ModulePlan
    // Recorded `Yield` / `Await` instructions awaiting bitmap materialization in `FinishSuspends`.
    suspend_instrs: List[PendingGenSuspend]
}

// Makes the generation state of body `bi`.
FnGen.New(a: &Arena, unit: &prism.ParseUnit, plan: &UnitPlan, fn_index: []u32, bi: int): GenError!FnGen from a, unit, plan, fn_index {
    layouts := plan.layouts
    need_this := plan.need_this[bi]
    br := &unit.bodies[bi]
    bs := &unit.scopes[bi]
    lay := &layouts[bi]
    kind := LumenKind(br)
    var cb := CodeBuilder.New(a, kind, Trunc[u16](lay.params))
    nd := bs.decls.Len()
    inited := try a.Slice[bool](nd)
    captured := try a.Slice[bool](nd)
    for i in 0..nd {
        inited[i] = false
        captured[i] = false
    }
    tdz_of := try TdzRegisterMap(a, lay)
    return FnGen(
        a: a,
        cb: cb,
        unit: unit,
        br: br,
        bs: bs,
        lay: lay,
        layouts: layouts,
        fn_index: fn_index,
        atoms: plan.atoms,
        map: plan.map,
        inferred_name: plan.inferred[bi],
        body: bi,
        uses_this: need_this && !br.kind.IsArrow(),
        resolves_global: false,
        pos: br.start_pos,
        temp_base: lay.params + 1 + lay.locals,
        temp_top: 0,
        temp_max: 0,
        cur_scope: 0,
        active_private_class: br.enclosing_class_idx,
        inited: inited,
        switch_scope: NoReg,
        case_inits: List[u32].New(a),
        captured: captured,
        tdz_of: tdz_of,
        tdz_checked: NoReg,
        ctx: List[JumpCtx].New(a),
        pending_labels: List[u32].New(a),
        label_start: 0,
        label_end: 0,
        routes: List[Route].New(a),
        ctx_serial: 0,
        ret_label: none,
        depth: 0,
        guard: plan.guard,
        isolated: plan.isolated,
        in_subtree: plan.in_subtree,
        import_map: plan.import_map,
        import_caps: List[ImportCapEntry].New(a),
        class_plans: plan.class_plans,
        using_stack: NoReg,
        in_module_unit: plan.in_module_unit,
        mod_plan: plan.mod_plan,
        suspend_instrs: List[PendingGenSuspend].New(a),
    )
}

// Checked builds: per local register of `lay`, no TDZ declaration yet (InitScope fills it in);
// an empty map in a release build, where Move asserts nothing.
TdzRegisterMap(a: &Arena, lay: &FnLayout): OutOfMemory!mut []i32 from a {
    n := if build.Profile == build.ProfileKind.Release { 0 } else { int(lay.locals) }
    m := try a.Slice[i32](n)
    for i in 0..n {
        m[i] = -1
    }
    return m
}

// The record kind of a Prism body, covering all 16 ECMAScript function/body kinds.
LumenKind(br: &prism.BodyRecord): FunctionKind {
    return match br.kind {
        .Script { FunctionKind.Script }
        .Module { FunctionKind.Module }
        .Function { FunctionKind.Normal }
        .Arrow { FunctionKind.Arrow }
        .Method { FunctionKind.Method }
        .Getter { FunctionKind.Getter }
        .Setter { FunctionKind.Setter }
        .ClassConstructor { FunctionKind.BaseCtor }
        .DerivedConstructor { FunctionKind.DerivedCtor }
        .Generator | .GeneratorMethod { FunctionKind.Generator }
        .AsyncFunction | .AsyncMethod { FunctionKind.Async }
        .AsyncArrow { FunctionKind.AsyncArrow }
        .AsyncGenerator | .AsyncGeneratorMethod { FunctionKind.AsyncGenerator }
        .ClassFieldInit { FunctionKind.FieldInit }
        .StaticBlock { FunctionKind.StaticBlock }
        .Eval { FunctionKind.Eval }
    }
}

// Enters one level of recursion over the tree at the node at `pos`, failing before the native
// stack runs out. Returns the enclosing node's position, which Leave restores, so each
// instruction's position entry names the node that emits it.
FnGen.Enter(mut self, pos: u32): GenStackOverflow!u32 {
    if self.guard.Exceeded(self.depth) {
        fail GenStackOverflow(pos: pos)
    }
    self.depth += 1
    prev := self.pos
    self.pos = pos
    return prev
}

// Leaves one level of recursion, back at the enclosing node's position `prev`.
FnGen.Leave(mut self, prev: u32) {
    self.depth -= 1
    self.pos = prev
}
