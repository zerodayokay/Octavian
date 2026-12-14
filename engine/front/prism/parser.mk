// Why: Defines parser configuration, stack-overflow guards, per-body AST builders, parser state, mark/rewind checkpoints, and identifier cooking.
// What: `ParseOptions`, `StackGuard`, `BodyBuilder`, `BodyUses`, `ParseOutput`, `Parser`, `ParserMark`, `FreezeBodies`, and `FreezeClasses`.
// How: Each function body owns an independent `BodyBuilder` and `StackGuard` checks remaining native stack (or depth when stack bounds are unavailable) to fail cleanly with `StackOverflow` `RangeError`.

import std.runtime
import prism.ts

// The Prism parser (03 1.3, L1-35): options, the per-body builder, the parser
// state, token helpers and identifier cooking. The grammar lives in the other parser_*.mk files.

/// Parser configuration options (`CT1.8`, `EB S6`).
export plain view struct ParseOptions {
    /// Force strict mode from the start (automatically true for Module goal).
    export strict: bool
    /// `cx.stack_limit` of the task running the parse, or 0 on a standalone parse
    /// task, which checks `runtime.StackRemaining()` against `stack_reserve` alone.
    export stack_limit: u64
    /// Native stack, in bytes, the parser keeps free beyond `stack_limit`.
    export stack_reserve: uint
    /// The key the atom table hashes script-controlled names with (to prevent
    /// hash-flooding): the cluster's secret in an engine. `Default` has a fixed key.
    export hash_key: HashKey
    /// True when parsing direct `eval` inside a function/method/field where `new.target` is allowed.
    export allow_new_target: bool
    /// True when parsing direct `eval` inside a method/constructor where `super.prop` is allowed.
    export allow_super_prop: bool
    /// True when parsing direct `eval` inside a derived constructor where `super()` is allowed.
    export allow_super_call: bool
    /// True when parsing direct `eval` inside a class field initializer (`arguments` disallowed).
    export in_class_field_init: bool
    /// True when Stage 2 `shared struct` declarations are enabled.
    export experimental_structs: bool
    /// Runtime JSX transform options for `.tsx` sources.
    export jsx: ts.JsxOptions
    /// Opt-in Phase-A/B Velox `schema<T>()` and `route.*<Req, Res>` `"VXSP"` v1 lowering.
    export velox_schema_lowering: bool
    /// Optional offline cross-file `"VXTS"` TypeSummary index for resolving `import type` inside `schema<T>()`.
    export vx_type_index: ?&VxTypeSummaryIndex
    /// Optional canonical module identifier of the unit being parsed for relative `import type` resolution.
    export vx_module_id: str
    /// Opt-in TypeScript annotation, declaration, and type-only import metadata on `ParseUnit.ts_meta`.
    export collect_ts_meta: bool
}

/// Returns default `ParseOptions`: a parse task's check with a 64 KiB reserve
/// and a fixed hash key, for tests and tools that parse their own input.
export ParseOptions.Default(): ParseOptions {
    return ParseOptions(
        strict: false,
        stack_limit: 0,
        stack_reserve: 65536,
        hash_key: HashKey.Of(0, 0),
        allow_new_target: false,
        allow_super_prop: false,
        allow_super_call: false,
        in_class_field_init: false,
        experimental_structs: false,
        jsx: ts.JsxOptions.Default(),
        velox_schema_lowering: false,
        vx_type_index: none,
        vx_module_id: "",
        collect_ts_meta: false,
    )
}

// Checked descents allowed instead of the stack check where the task's stack
// bounds are unknown (`runtime.StackBounds` gives (0, 0) on a foreign thread):
// about 400 nested parentheses, two checked descents each.
const UnknownBoundsMaxDepth: u32 = 800

/// Stack-overflow check reduced at start to one comparison per descent: the stack is too deep once
/// `runtime.StackRemaining()` drops below the floor, the distance from the stack's low bound to
/// the stack limit plus the reserve. Used by Prism's parser, scope walks, and Lumen's generator.
export struct StackGuard {
    floor: uint
    known: bool
}

/// The guard of the running task: `stack_limit` is the lower stack bound (0 for none), `reserve` the bytes
/// kept free above it. On a task whose bounds are unknown it counts descents instead.
export StackGuard.New(stack_limit: u64, reserve: uint): StackGuard {
    (lo, hi) := runtime.StackBounds()
    if lo == 0 && hi == 0 {
        return StackGuard(floor: 0, known: false)
    }
    lo64 := u64(lo)
    var floor := reserve
    if stack_limit > lo64 {
        floor += uint(stack_limit - lo64)
    }
    return StackGuard(floor: floor, known: true)
}

/// True when one more recursive descent, `depth` deep, would cross the stack limit.
export StackGuard.Exceeded(&self, depth: u32): bool {
    if !self.known {
        return depth >= UnknownBoundsMaxDepth
    }
    return runtime.StackRemaining() < self.floor
}

// Cover grammar error kind attached to an expression node until disambiguated.
enum CoverKind {
    InitName       // `{ a = 1 }` shorthand initializer
    DuplicateProto // a second `__proto__: v`, an error only in a literal that stays one (13.2.5.1)
}

struct CoverError {
    node_idx: u32
    kind: CoverKind
    pos: u32
    // Reported, or dropped where its expression became a pattern.
    cleared: bool
}

// A TypeScript constructor parameter property (`constructor(public x: number)`).
struct TsParamProp {
    atom: u32
    pos: u32
}

// A `const enum` member value recorded for compile-time inlining (`E.A`, `E["A"]`).
struct ConstEnumEntry {
    enum_atom: u32
    member_atom: u32
    is_str: bool
    num_val: f64
    str_lit: u32
}

// Per-body mutable builder during recursive-descent parsing.
struct BodyBuilder {
    body_id: u32
    parent_body_id: i32
    kind: FunctionKind
    name_atom: u32
    start_pos: u32
    end_pos: u32
    body_start_pos: u32
    body_end_pos: u32
    param_end_pos: u32
    strict: bool
    has_use_strict: bool
    is_module: bool
    in_generator: bool
    in_async: bool
    forbid_yield_in_params: bool
    forbid_await_in_params: bool
    in_static_block: bool
    // A class field initializer or static block, or an arrow inside one:
    // ContainsArguments descends into arrows (ECMA-262 15.7.1).
    forbids_arguments: bool
    allow_return: bool
    allow_new_target: bool
    allow_super_prop: bool
    allow_super_call: bool
    has_simple_params: bool
    has_dup_params: bool
    dup_param_pos: u32
    has_strict_param_err: bool
    strict_param_err_pos: u32
    strict_fn_name_err: bool
    strict_fn_name_err_pos: u32
    declared_param_count: u16
    length_count: u16
    uses: BodyUses
    has_with: bool
    needs_home_object: bool
    in_loop: bool
    in_switch: bool
    nodes: List[AstNode]
    extra: List[u32]
    params_node: u32
    imports: List[ImportEntry]
    exports: List[ExportEntry]
    private_uses: List[PrivateNameUse]
    enclosing_class_idx: i32
    // Cover errors in node order (each is added right after its node), and how many are pending.
    cover_errs: List[CoverError]
    cover_live: u32
    active_labels: List[u32]
    active_label_is_loop: List[bool]
    ts_param_props: List[TsParamProp]
    saved_const_enums: int
    // The deferred JSX reference lists' lengths when this body began, restored if it is dropped (`B-2`).
    saved_jsx: JsxDeferredMark
    // Opt-in TS metadata list lengths when this body began, restored if it is dropped.
    saved_ts_annots: int
    saved_ts_decls: int
}

BodyBuilder.New(
    a: &Arena,
    body_id: u32,
    parent_body_id: i32,
    kind: FunctionKind,
    strict: bool,
    is_module: bool,
    start_pos: u32,
    enclosing_class_idx: i32,
): OutOfMemory!BodyBuilder {
    var nodes := List[AstNode].New(a)
    // Reserve index 0 for `Program` root node.
    try nodes.Push(AstNode(kind: NodeKind.Program, flags: 0, pos: start_pos, a: 0, b: 0))
    return BodyBuilder(
        body_id: body_id,
        parent_body_id: parent_body_id,
        kind: kind,
        name_atom: NoAtom,
        start_pos: start_pos,
        end_pos: start_pos,
        body_start_pos: start_pos,
        body_end_pos: start_pos,
        param_end_pos: 0,
        strict: strict,
        has_use_strict: false,
        is_module: is_module,
        in_generator: kind.IsGenerator(),
        in_async: kind.IsAsync(),
        forbid_yield_in_params: false,
        forbid_await_in_params: false,
        in_static_block: kind == FunctionKind.StaticBlock,
        forbids_arguments: kind == FunctionKind.ClassFieldInit || kind == FunctionKind.StaticBlock,
        allow_return: false,
        allow_new_target: false,
        allow_super_prop: false,
        allow_super_call: false,
        has_simple_params: true,
        has_dup_params: false,
        dup_param_pos: 0,
        has_strict_param_err: false,
        strict_param_err_pos: 0,
        strict_fn_name_err: false,
        strict_fn_name_err_pos: 0,
        declared_param_count: 0,
        length_count: 0,
        uses: BodyUses.None(),
        has_with: false,
        needs_home_object: kind.HasHomeObject(),
        in_loop: false,
        in_switch: false,
        nodes: nodes,
        extra: List[u32].New(a),
        params_node: 0,
        imports: List[ImportEntry].New(a),
        exports: List[ExportEntry].New(a),
        private_uses: List[PrivateNameUse].New(a),
        enclosing_class_idx: enclosing_class_idx,
        cover_errs: List[CoverError].New(a),
        cover_live: 0,
        active_labels: List[u32].New(a),
        active_label_is_loop: List[bool].New(a),
        ts_param_props: List[TsParamProp].New(a),
        saved_const_enums: 0,
        saved_jsx: JsxDeferredMark.Empty(),
        saved_ts_annots: 0,
        saved_ts_decls: 0,
    )
}

// The finished body as the parse unit keeps it: the builder's lists become its
// slices where they are, with no copy.
BodyBuilder.Freeze(self): BodyRecord from self {
    BodyBuilder(
        body_id, parent_body_id, kind, name_atom, start_pos, end_pos, body_start_pos, body_end_pos,
        param_end_pos, strict, has_use_strict, is_module, has_simple_params, has_dup_params,
        dup_param_pos, has_strict_param_err, strict_param_err_pos, strict_fn_name_err,
        strict_fn_name_err_pos, declared_param_count, length_count, uses, has_with,
        needs_home_object, nodes, extra, params_node, imports, exports, private_uses,
        enclosing_class_idx, cover_errs, active_labels, active_label_is_loop, ts_param_props,
        allow_new_target, allow_super_prop, allow_super_call, forbids_arguments, ..
    ) := self
    // Parse-time state, left to the arena.
    _ = cover_errs
    _ = active_labels
    _ = active_label_is_loop
    _ = ts_param_props
    return BodyRecord(
        body_id: body_id,
        parent_body_id: parent_body_id,
        kind: kind,
        name_atom: name_atom,
        start_pos: start_pos,
        end_pos: end_pos,
        body_start_pos: body_start_pos,
        body_end_pos: body_end_pos,
        param_end_pos: param_end_pos,
        strict: strict,
        has_use_strict: has_use_strict,
        is_module: is_module,
        has_simple_params: has_simple_params,
        has_dup_params: has_dup_params,
        dup_param_pos: dup_param_pos,
        has_strict_param_err: has_strict_param_err,
        strict_param_err_pos: strict_param_err_pos,
        strict_fn_name_err: strict_fn_name_err,
        strict_fn_name_err_pos: strict_fn_name_err_pos,
        declared_param_count: declared_param_count,
        length_count: length_count,
        uses_this: uses.this,
        uses_arguments: uses.arguments,
        uses_new_target: uses.new_target,
        uses_super_prop: uses.super_prop,
        uses_super_call: uses.super_call,
        allow_new_target: allow_new_target,
        allow_super_prop: allow_super_prop,
        allow_super_call: allow_super_call,
        forbids_arguments: forbids_arguments,
        has_direct_eval: uses.direct_eval,
        has_sloppy_direct_eval: uses.sloppy_direct_eval,
        has_with: has_with,
        needs_home_object: needs_home_object,
        nodes: nodes.Done()[..],
        extra: extra.Done()[..],
        params_node: params_node,
        imports: imports.Done()[..],
        exports: exports.Done()[..],
        private_uses: private_uses.Done()[..],
        enclosing_class_idx: enclosing_class_idx,
    )
}

BodyBuilder.AddNode(mut self, node: AstNode): OutOfMemory!u32 {
    idx := Trunc[u32](self.nodes.Len())
    try self.nodes.Push(node)
    return idx
}

BodyBuilder.PushExtra(mut self, val: u32): OutOfMemory!u32 {
    idx := Trunc[u32](self.extra.Len())
    try self.extra.Push(val)
    return idx
}

BodyBuilder.PushExtraSlice(mut self, vals: []u32): OutOfMemory!u32 {
    start := Trunc[u32](self.extra.Len())
    for v in vals {
        try self.extra.Push(v)
    }
    return start
}

// Attaches a cover error to `node_idx`, the node just added: the list stays in node order.
BodyBuilder.AddCoverErr(mut self, node_idx: u32, kind: CoverKind, pos: u32): OutOfMemory!void {
    try self.cover_errs.Push(CoverError(node_idx: node_idx, kind: kind, pos: pos, cleared: false))
    self.cover_live += 1
}

// The index of the pending cover error of `node_idx`, or -1: one binary search
// of the list, which is in node order, so a large cover is no quadratic cost.
BodyBuilder.FindCoverErr(&self, node_idx: u32): int {
    items := self.cover_errs.Items()
    var lo := 0
    var hi := items.Len()
    for lo < hi {
        mid := lo + (hi - lo) / 2
        if items[mid].node_idx < node_idx {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    if lo < items.Len() && items[lo].node_idx == node_idx && !items[lo].cleared {
        return lo
    }
    return -1
}

// Clears the cover error at `i`; the list empties once none is pending.
BodyBuilder.DropCoverErr(mut self, i: int) {
    self.cover_errs.ItemsMut()[i].cleared = true
    self.cover_live -= 1
    if self.cover_live == 0 {
        self.cover_errs.Clear()
    }
}

// What a body's code refers to that closure conversion must provide:
// an arrow takes these from its enclosing function, so an arrow's own uses are
// told from its parent's even for the parameters it parses in the parent.
struct BodyUses {
    this: bool
    arguments: bool
    new_target: bool
    super_prop: bool
    super_call: bool
    direct_eval: bool
    sloppy_direct_eval: bool
}

BodyUses.None(): BodyUses {
    return BodyUses(
        this: false,
        arguments: false,
        new_target: false,
        super_prop: false,
        super_call: false,
        direct_eval: false,
        sloppy_direct_eval: false,
    )
}

// What a parse produces besides the bodies, which becomes the `ParseUnit` without a copy.
view struct ParseOutput {
    atoms: AtomTable
    lits: LiteralTable
    diags: List[ParseDiagnostic]
}

ParseOutput.New(a: &Arena, hash_key: HashKey): OutOfMemory!ParseOutput from a {
    return ParseOutput(
        atoms: try AtomTable.New(a, hash_key),
        lits: LiteralTable.New(a),
        diags: List[ParseDiagnostic].New(a),
    )
}

struct JsxAutoRef {
    body_idx: int
    node_idx: u32
    kind: u8
}

// Recursive-descent parser state across a `Source`.
struct Parser {
    a: &Arena
    src: Source
    opts: ParseOptions
    lex: Lexer
    cur: Token
    prev_tok: Token
    out: ParseOutput
    // Every body by id; their lists become the records' slices when the parse ends (FreezeBodies).
    bodies: BodyBuilders
    // The body being parsed; its parent link leads back out of it.
    cur_body_idx: int
    // Every class by id, and the private names each declares.
    classes: List[ClassMeta]
    class_decls: List[List[PrivateNameDecl]]
    // Items of the list being parsed (statements, elements, arguments), pushed
    // and taken back in stack order, so nested lists share one buffer.
    scratch: List[u32]
    // Labels directly before the statement about to be parsed (`a: b: while`):
    // they label it too (ECMA-262 14.13).
    label_chain: u32
    depth: u32
    guard: StackGuard
    eval_atom: u32
    arguments_atom: u32
    proto_atom: u32
    default_atom: u32
    constructor_atom: u32
    async_atom: u32
    await_atom: u32
    let_atom: u32
    // TypeScript mode: types are parsed and erased; `tsx` also enables JSX.
    ts: bool
    tsx: bool
    // Tracks which automatic-runtime helpers were emitted anywhere in this unit.
    jsx_auto_used_jsx: bool
    jsx_auto_used_jsxs: bool
    jsx_auto_used_fragment: bool
    jsx_auto_used_ssr_tpl: bool
    jsx_auto_refs: List[JsxAutoRef]
    jsx_ssr_templates: List[JsxSsrTemplate]
    jsx_ssr_tpl_refs: List[JsxSsrTplRef]
    // Where the first TypeScript-only parameter syntax (`a?`, `a: T`) of the parenthesized
    // list being parsed is, NoTsCover if none: the list must then be an arrow's parameters.
    ts_cover_pos: u32
    // Parsing a conditional's true arm, outside any parentheses opened in it (TsArrowReturnType).
    ts_in_cond_true: bool
    // In-scope `const enum` members for compile-time inlining.
    const_enums: List[ConstEnumEntry]
    // Opt-in Velox type declarations, imports, re-exports, and deferred schema lowering entries.
    vx_type_decls: List[VxTypeDeclSpan]
    vx_type_imports: List[VxTypeImport]
    vx_type_reexports: List[VxTypeReExport]
    vx_pending_schemas: List[VxPendingSchema]
    // Opt-in TypeScript side-tables populated when `opts.collect_ts_meta` is true.
    ts_annots: List[TsAnnotSpan]
    ts_decls: List[TsDeclSpan]
    ts_imports: List[TsImportRecord]
}

// No TypeScript-only parameter syntax in the list being parsed.
const NoTsCover: u32 = 0xFFFF_FFFF

Parser.New(a: &Arena, src: Source, opts: ParseOptions): ParseResultError!Parser from a, src {
    is_mod := src.kind.IsModule() || src.goal == ParseGoal.ModuleGoal
    root_strict := opts.strict || is_mod
    var lex := try Lexer.NewBytes(a, src.bytes, is_mod, root_strict)
    lex.SetTs(src.kind.IsTypeScript())
    var out := try ParseOutput.New(a, opts.hash_key)
    opts_owned := ParseOptions(
        strict: opts.strict,
        stack_limit: opts.stack_limit,
        stack_reserve: opts.stack_reserve,
        hash_key: opts.hash_key,
        allow_new_target: opts.allow_new_target,
        allow_super_prop: opts.allow_super_prop,
        allow_super_call: opts.allow_super_call,
        in_class_field_init: opts.in_class_field_init,
        experimental_structs: opts.experimental_structs,
        jsx: ts.JsxOptions(
            mode: opts.jsx.mode,
            factory: try a.Dup(opts.jsx.factory),
            fragment_factory: try a.Dup(opts.jsx.fragment_factory),
            import_source: try a.Dup(opts.jsx.import_source),
            ssr_template_lowering: opts.jsx.ssr_template_lowering,
            ssr_template_defs: opts.jsx.ssr_template_defs,
        ),
        velox_schema_lowering: opts.velox_schema_lowering,
        vx_type_index: none,
        vx_module_id: try a.Dup(opts.vx_module_id),
        collect_ts_meta: opts.collect_ts_meta,
    )
    eval_atom := try out.atoms.Intern("eval")
    arguments_atom := try out.atoms.Intern("arguments")
    _ = try out.atoms.Intern("this")
    _ = try out.atoms.Intern("new.target")
    proto_atom := try out.atoms.Intern("__proto__")
    default_atom := try out.atoms.Intern("default")
    constructor_atom := try out.atoms.Intern("constructor")
    async_atom := try out.atoms.Intern("async")
    await_atom := try out.atoms.Intern("await")
    let_atom := try out.atoms.Intern("let")

    root_kind := match src.goal {
        .ModuleGoal { FunctionKind.Module }
        .EvalGoal { FunctionKind.Eval }
        _ { if is_mod { FunctionKind.Module } else { FunctionKind.Script } }
    }
    var root_body := try BodyBuilder.New(a, 0, -1, root_kind, root_strict, is_mod, 0, -1)
    root_body.allow_new_target = opts.allow_new_target
    root_body.allow_super_prop = opts.allow_super_prop
    root_body.allow_super_call = opts.allow_super_call
    root_body.forbids_arguments = opts.in_class_field_init
    root_body.allow_return = src.goal == ParseGoal.FunctionGoal
    var bodies := BodyBuilders.New(a)
    try bodies.Push(root_body)

    first_tok := try lex.NextToken(LexGoal.HashbangOrRegExp)
    return Parser(
        a: a,
        src: src,
        opts: opts_owned,
        lex: lex,
        cur: first_tok,
        prev_tok: Token(kind: TokenKind.Eof, flags: 0, start: 0, len: 0, aux: 0),
        out: out,
        bodies: bodies,
        cur_body_idx: 0,
        classes: List[ClassMeta].New(a),
        class_decls: List[List[PrivateNameDecl]].New(a),
        scratch: List[u32].New(a),
        label_chain: 0,
        depth: 0,
        guard: StackGuard.New(opts.stack_limit, opts.stack_reserve),
        eval_atom: eval_atom,
        arguments_atom: arguments_atom,
        proto_atom: proto_atom,
        default_atom: default_atom,
        constructor_atom: constructor_atom,
        async_atom: async_atom,
        await_atom: await_atom,
        let_atom: let_atom,
        ts: src.kind.IsTypeScript(),
        tsx: src.kind == SourceKind.Tsx || src.kind == SourceKind.TsxModule,
        jsx_auto_used_jsx: false,
        jsx_auto_used_jsxs: false,
        jsx_auto_used_fragment: false,
        jsx_auto_used_ssr_tpl: false,
        jsx_auto_refs: List[JsxAutoRef].New(a),
        jsx_ssr_templates: List[JsxSsrTemplate].New(a),
        jsx_ssr_tpl_refs: List[JsxSsrTplRef].New(a),
        ts_cover_pos: NoTsCover,
        ts_in_cond_true: false,
        const_enums: List[ConstEnumEntry].New(a),
        vx_type_decls: List[VxTypeDeclSpan].New(a),
        vx_type_imports: List[VxTypeImport].New(a),
        vx_type_reexports: List[VxTypeReExport].New(a),
        vx_pending_schemas: List[VxPendingSchema].New(a),
        ts_annots: List[TsAnnotSpan].New(a),
        ts_decls: List[TsDeclSpan].New(a),
        ts_imports: List[TsImportRecord].New(a),
    )
}

// Every body's record, by id: each builder's lists become the record's slices.
FreezeBodies(a: &Arena, builders: mut BodyBuilders): OutOfMemory![]BodyRecord from a *builders into a {
    var out := try List[BodyRecord].WithCapacity(a, builders.Len())
    // Builders are by id, so popping them gives the records last id first.
    for b := builders.Pop() {
        try out.Push(b.Freeze())
    }
    recs := out.Done()
    recs.Reverse()
    return recs[..]
}

// Every class's private names, by id.
FreezeClasses(a: &Arena, metas: &List[ClassMeta], decls: mut List[List[PrivateNameDecl]]): OutOfMemory![]ClassPrivateInfo from a *decls into a {
    var out := try List[ClassPrivateInfo].WithCapacity(a, metas.Len())
    for d := decls.Pop() {
        m := metas.Items()[decls.Len()]
        try out.Push(ClassPrivateInfo(
            class_id: m.class_id,
            parent_class_id: m.parent_class_id,
            owner_body_id: m.owner_body_id,
            start_pos: m.start_pos,
            end_pos: m.end_pos,
            decls: d.Done()[..],
        ))
    }
    infos := out.Done()
    infos.Reverse()
    return infos[..]
}

// A class's place among the classes of the source.
struct ClassMeta {
    start_pos: u32
    end_pos: u32
    class_id: u32
    parent_class_id: i32
    owner_body_id: u32
}

// The body being parsed.
Parser.CurBody(&self): &BodyBuilder from self {
    return self.bodies.At(self.cur_body_idx)
}

Parser.CurBodyMut(mut self): mut BodyBuilder from self {
    i := self.cur_body_idx
    return self.bodies.AtMut(i)
}

// Records an early error found while parsing or analysing a body (ranked deterministically at completion).
Parser.AddDiag(mut self, phase: ErrorPhase, kind: ParseErrorKind, pos: u32, len: u32): OutOfMemory!void {
    try self.out.diags.Push(ParseDiagnostic(phase: phase, kind: kind, pos: pos, len: len))
}

// Pushes an item of the list being parsed.
Parser.ScratchPush(mut self, v: u32): OutOfMemory!void {
    try self.scratch.Push(v)
}

// Moves the items pushed since `mark` to the current body's `extra` and
// returns where they start; the scratch stack is back at `mark`.
Parser.ScratchToExtra(mut self, mark: int): OutOfMemory!u32 {
    i := self.cur_body_idx
    b := self.bodies.AtMut(i)
    start := Trunc[u32](b.extra.Len())
    for v in self.scratch.Items()[mark..] {
        try b.extra.Push(v)
    }
    self.scratch.Truncate(mark)
    return start
}

// As `ScratchToExtra`, with the item count stored first: returns the count's index.
Parser.ScratchToCountedExtra(mut self, mark: int): OutOfMemory!u32 {
    n := Trunc[u32](self.scratch.Len() - mark)
    span := try self.CurBodyMut().PushExtra(n)
    _ = try self.ScratchToExtra(mark)
    return span
}

// Stack guard for a tree walk that tracks its own `depth`.
Parser.CheckWalkDepth(&self, depth: u32): ParseError!void {
    if self.guard.Exceeded(depth) {
        fail ParseError(kind: ParseErrorKind.StackOverflow, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
}

// Fails with `StackOverflow` (`RangeError`) before a recursive descent that would cross the stack limit.
Parser.CheckStack(&self, pos: u32): ParseResultError!void {
    if self.guard.Exceeded(self.depth) {
        fail ParseError(kind: ParseErrorKind.StackOverflow, pos: pos, phase: ErrorPhase.Syntax)
    }
}

Parser.Advance(mut self, goal: LexGoal): ParseResultError!Token {
    old := self.cur
    self.prev_tok = old
    self.cur = try self.lex.NextToken(goal)
    return old
}

// A rewind point for the few lookaheads JavaScript needs past `self.cur`.
struct ParserMark {
    lex: LexerCheckpoint
    cur: Token
    prev: Token
    ts_annots_len: int
    ts_decls_len: int
    ts_imports_len: int
}

Parser.Mark(&self): ParserMark {
    return ParserMark(
        lex: self.lex.Save(),
        cur: self.cur,
        prev: self.prev_tok,
        ts_annots_len: self.ts_annots.Len(),
        ts_decls_len: self.ts_decls.Len(),
        ts_imports_len: self.ts_imports.Len(),
    )
}

Parser.Rewind(mut self, m: ParserMark) {
    self.lex.Restore(m.lex)
    self.cur = m.cur
    self.prev_tok = m.prev
    self.ts_annots.Truncate(m.ts_annots_len)
    self.ts_decls.Truncate(m.ts_decls_len)
    self.ts_imports.Truncate(m.ts_imports_len)
}

// The kind of the token after `self.cur` (Eof on a lexical error there, which
// the real parse reports); the parser is left where it was.
Parser.PeekToken(mut self): Token {
    m := self.Mark()
    _ = self.Advance(LexGoal.Div) else {
        self.Rewind(m)
        return Token(kind: TokenKind.Eof, flags: 0, start: m.cur.start, len: 0, aux: 0)
    }
    next := self.cur
    self.Rewind(m)
    return next
}

// The byte after `self.cur` past spaces and tabs, or 0 where a comment, a line
// terminator, a non-ASCII byte or the end leaves the next token to the lexer.
Parser.ByteAfterCur(&self): u8 {
    bytes := self.src.bytes
    var i := int(self.cur.start) + int(self.cur.len)
    for i < bytes.Len() {
        c := bytes[i]
        match c {
            0x20 | 0x09 | 0x0B | 0x0C { i += 1 }   // space, tab, VT, FF
            0x2F | 0x3C | 0x0A | 0x0D { return 0 } // '/', '<' (an HTML comment), LF, CR
            _ { return if c >= 0x80 { 0 } else { c } }
        }
    }
    return 0
}

// True iff `tok` is the contextual keyword `word`, written without escapes.
Parser.IsContextual(&self, tok: Token, word: str): bool {
    return TokIsContextual(self.src.bytes, tok, word)
}

Parser.Expect(mut self, kind: TokenKind, goal: LexGoal): ParseResultError!Token {
    if self.cur.kind != kind {
        k := if self.cur.kind == TokenKind.Eof { ParseErrorKind.UnexpectedEof } else { ParseErrorKind.UnexpectedToken }
        fail ParseError(kind: k, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    return try self.Advance(goal)
}

Parser.ConsumeSemicolon(mut self, goal: LexGoal): ParseResultError!void {
    if self.cur.kind == TokenKind.Semicolon {
        _ = try self.Advance(goal)
        return
    }
    if self.cur.kind == TokenKind.RBrace || self.cur.kind == TokenKind.Eof || self.cur.HasNewlineBefore() {
        return
    }
    fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
}

// Cooks an `IdentifierName` (allows keywords and escaped keywords, e.g. property names, export names).
Parser.CookIdentNameAtom(mut self, tok: Token): ParseResultError!u32 {
    if tok.kind == TokenKind.Ident || tok.kind == TokenKind.PrivateIdent {
        cooked := try CookIdentifier(self.a, self.src.bytes, tok)
        return try self.out.atoms.Intern(cooked)
    }
    s := str.From(self.src.bytes[int(tok.start)..int(tok.start + tok.len)]) else {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: tok.start, phase: ErrorPhase.Syntax)
    }
    return try self.out.atoms.Intern(s)
}

// True where `await` starts an AwaitExpression: an async function's body, and a
// module's top level (ECMA-262 15.8, 16.1). A module's other bodies reserve it.
Parser.AwaitIsExpr(&self): bool {
    b := self.CurBody()
    return !b.in_static_block && (b.in_async || b.kind == FunctionKind.Module)
}

// Checks whether `tok` is valid as an `IdentifierReference` / `BindingIdentifier` / `LabelIdentifier` in current body context.
Parser.IsIdentTokenAllowed(&self, tok: Token): bool {
    if tok.kind == TokenKind.Ident {
        return true
    }
    if tok.kind == TokenKind.KwYield {
        b := self.CurBody()
        return !b.strict && !b.in_generator && !b.forbid_yield_in_params
    }
    if tok.kind == TokenKind.KwAwait {
        b := self.CurBody()
        return !b.is_module && !b.in_async && !b.forbid_await_in_params && !b.in_static_block
    }
    return false
}

// Records the first name a strict body forbids, found before the directive that makes it strict.
Parser.NoteLateStrictErr(mut self, pos: u32) {
    b := self.CurBodyMut()
    if !b.has_strict_param_err {
        b.has_strict_param_err = true
        b.strict_param_err_pos = pos
    }
}

// Cooks an identifier reference / binding identifier, enforcing escaped-keyword and strict-reserved rules.
// If `record_late_strict` is true (e.g. function params/name before directive prologue), records strict errors for later check.
Parser.CookContextIdentAtom(mut self, tok: Token, is_binding: bool, record_late_strict: bool): ParseResultError!u32 {
    if !self.IsIdentTokenAllowed(tok) {
        if tok.kind == TokenKind.KwYield {
            fail ParseError(kind: ParseErrorKind.IllegalYield, pos: tok.start, phase: ErrorPhase.Syntax)
        }
        if tok.kind == TokenKind.KwAwait {
            fail ParseError(kind: ParseErrorKind.IllegalAwait, pos: tok.start, phase: ErrorPhase.Syntax)
        }
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: tok.start, phase: ErrorPhase.Syntax)
    }
    if tok.kind == TokenKind.KwYield {
        if record_late_strict {
            self.NoteLateStrictErr(tok.start)
        }
        return try self.out.atoms.Intern("yield")
    }
    if tok.kind == TokenKind.KwAwait {
        return self.await_atom
    }
    cooked := try CookIdentifier(self.a, self.src.bytes, tok)
    cls := ClassifyWord(cooked)
    b := self.CurBody()
    b_strict := b.strict
    if tok.HasEscape() {
        is_res := match cls.kw_class {
            .ReservedKeyword { true }
            .StrictReserved { b_strict }
            .AwaitKeyword { b.is_module || b.in_async || b.in_static_block }
            .YieldKeyword { b_strict || b.in_generator }
            _ { false }
        }
        if is_res {
            fail ParseError(kind: ParseErrorKind.EscapedKeyword, pos: tok.start, phase: ErrorPhase.Syntax)
        }
    }
    if cls.kw_class == KeywordClass.StrictReserved {
        if b_strict {
            fail ParseError(kind: ParseErrorKind.StrictReservedWord, pos: tok.start, phase: ErrorPhase.Syntax)
        }
        if record_late_strict {
            self.NoteLateStrictErr(tok.start)
        }
    }
    atom := try self.out.atoms.Intern(cooked)
    if is_binding && (atom == self.eval_atom || atom == self.arguments_atom) {
        if b_strict {
            fail ParseError(kind: ParseErrorKind.StrictEvalOrArguments, pos: tok.start, phase: ErrorPhase.BodyAnalysis)
        }
        if record_late_strict {
            self.NoteLateStrictErr(tok.start)
        }
    }
    return atom
}
