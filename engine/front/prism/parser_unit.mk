// Why: Orchestrates the end-to-end parse of a complete `Source` through root-body parsing, Phase A/B early errors, and scope analysis.
// What: `ParseSource`.
// How: Parses the root statement list and child bodies, runs cross-body private-name and module-record validation, freezes builders into `ParseUnit`, and executes `AnalyzeScopes`.

/// Parses `src` with full ECMA-262 grammar, static early errors, and scope/closure analysis.
export ParseSource(a: &Arena, src: Source into a, opts: ParseOptions): ParseResultError!ParseUnit from a, src {
    if idx := opts.vx_type_index {
        var adapter := VxIndexResolver.New(idx)
        var unit := try ParseSourceInternal(a, src, opts, mut adapter, false)
        unit.vx_type_deps = adapter.Deps()
        return unit
    }
    var no_res := VxNoTypeResolver(unused: 0)
    return try ParseSourceInternal(a, src, opts, mut no_res, false)
}

/// Like `ParseSource`, resolving cross-file `import type` references inside `schema<T>()` and
/// `route.*<Req, Res>(...)` lazily through `resolver`.
export ParseSourceWithTypeResolver[R: VxTypeResolver](
    a: &Arena,
    src: Source into a,
    opts: ParseOptions,
    resolver: mut R,
): ParseResultError!ParseUnit from a, src {
    return try ParseSourceInternal(a, src, opts, resolver, false)
}

ParseSourceInternal[R: VxTypeResolver](
    a: &Arena,
    src: Source into a,
    opts: ParseOptions,
    resolver: mut R,
    skip_schema_lowering: bool,
): ParseResultError!ParseUnit from a, src {
    empty: [0]EvalPrivateName = []
    return try ParseWithPrivates(a, src, opts, resolver, skip_schema_lowering, &empty)
}

// ECMA-262 19.2.1.1 PerformEval (sec-performeval)
/// Parse a direct eval source in its caller's private environment.
export ParseDirectEval(a: &Arena, src: Source into a, opts: ParseOptions, names: []EvalPrivateName): ParseResultError!ParseUnit from a, src {
    var no_res := VxNoTypeResolver(unused: 0)
    return try ParseWithPrivates(a, src, opts, mut no_res, false, names)
}

ParseWithPrivates[R: VxTypeResolver](
    a: &Arena,
    src: Source into a,
    opts: ParseOptions,
    resolver: mut R,
    skip_schema_lowering: bool,
    names: []EvalPrivateName,
): ParseResultError!ParseUnit from a, src {
    var p := try Parser.New(a, src, opts)
    var outer := List[EvalPrivateBinding].New(a)
    if p.CurBody().kind == FunctionKind.Eval {
        for name in names {
            atom := try p.out.atoms.Intern(name.name)
            try outer.Push(EvalPrivateBinding(atom: atom, capture: name.capture))
        }
    }
    is_mod := p.CurBody().is_module

    // The root statement list and its directive prologue.
    span_idx := try p.ParseBodyStatements(true, is_mod, true)
    // The root closes last and runs Phase A over all the finished bodies.
    try p.EndBody(0, span_idx, src.Len())

    // Phase B cross-body early errors (AllPrivateIdentifiersValid, module exports).
    try p.CheckCrossBodyEarlyErrors(outer.Items())
    if is_mod {
        try p.CheckModuleEarlyErrors()
    }
    if !skip_schema_lowering && p.vx_pending_schemas.Len() > 0 {
        try p.LowerPendingVxSchemasWith(resolver)
    }
    var vx_summary: []u8 = &VxEmptyBytesArr
    if p.ts && p.opts.velox_schema_lowering && is_mod {
        vx_summary = try BuildVxTypeSummary(
            a,
            p.src.bytes,
            p.vx_type_decls.Items(),
            p.vx_type_imports.Items(),
            p.vx_type_reexports.Items(),
        )
    }

    // The parser's tables become the unit's where they are, with no copy.
    line_table := try p.lex.SnapshotLineTable(a)
    guard := p.guard
    var Parser(lex, out, bodies: builders, classes: metas, class_decls, scratch, jsx_auto_refs, jsx_ssr_templates, jsx_ssr_tpl_refs, const_enums, vx_type_decls, vx_type_imports, vx_type_reexports, vx_pending_schemas, ts_annots, ts_decls, ts_imports, ..) := p
    // Parse-time state, left to the arena.
    _ = lex
    _ = scratch
    _ = jsx_auto_refs
    _ = jsx_ssr_templates
    _ = jsx_ssr_tpl_refs
    _ = const_enums
    _ = vx_type_decls
    _ = vx_type_imports
    _ = vx_type_reexports
    _ = vx_pending_schemas
    ts_meta := if opts.collect_ts_meta {
        TsUnitMeta(
            annots: ts_annots.Done()[..],
            decls: ts_decls.Done()[..],
            imports: ts_imports.Done()[..],
        )
    } else {
        _ = ts_annots
        _ = ts_decls
        _ = ts_imports
        TsUnitMeta.Empty()
    }
    bodies := try FreezeBodies(a, mut builders)
    classes := try FreezeClasses(a, &metas, mut class_decls)
    ParseOutput(atoms, lits, diags: diag_list) := out
    diags := diag_list.Done()[..]
    // Scope analysis, closure conversion, capture-by-value, `arguments`/`this` modes, and `ScopeDescriptor`s.
    scopes := try AnalyzeScopes(a, &atoms, bodies, guard)
    return ParseUnit(
        source_bytes: src.bytes,
        atoms: atoms,
        lits: lits,
        line_table: line_table,
        bodies: bodies,
        classes: classes,
        eval_privates: outer.Done()[..],
        scopes: scopes,
        diagnostics: diags,
        canonical_error: SelectCanonicalError(diags),
        vx_type_summary: vx_summary,
        vx_type_deps: VxNoTypeDeps,
        ts_meta: ts_meta,
    )
}
