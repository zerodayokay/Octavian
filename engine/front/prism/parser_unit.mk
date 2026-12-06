// Why: Orchestrates the end-to-end parse of a complete `Source` through root-body parsing, Phase A/B early errors, and scope analysis.
// What: `ParseSource`.
// How: Parses the root statement list and child bodies, runs cross-body private-name and module-record validation, freezes builders into `ParseUnit`, and executes `AnalyzeScopes`.

/// Parses `src` with full ECMA-262 grammar, static early errors, and scope/closure analysis.
export ParseSource(a: &Arena, src: Source into a, opts: ParseOptions): ParseResultError!ParseUnit from a, src {
    var p := try Parser.New(a, src, opts)
    is_mod := p.CurBody().is_module

    // The root statement list and its directive prologue.
    span_idx := try p.ParseBodyStatements(true, is_mod, true)
    // Phase A body analysis of the root body.
    try p.EndBody(0, span_idx, src.Len())

    // Phase B cross-body early errors (AllPrivateIdentifiersValid, module exports).
    try p.CheckCrossBodyEarlyErrors()
    if is_mod {
        try p.CheckModuleEarlyErrors()
    }

    // The parser's tables become the unit's where they are, with no copy.
    line_table := try p.lex.SnapshotLineTable(a)
    guard := p.guard
    var Parser(lex, out, bodies: builders, classes: metas, class_decls, scratch, const_enums, ..) := p
    // Parse-time state, left to the arena.
    _ = lex
    _ = scratch
    _ = const_enums
    bodies := try FreezeBodies(a, mut builders)
    classes := try FreezeClasses(a, &metas, mut class_decls)
    ParseOutput(atoms, lits, diags: diag_list) := out
    diags := diag_list.Done()[..]
    // Scope analysis, closure conversion, capture-by-value, `arguments`/`this` modes, and `ScopeDescriptor`s.
    scopes := try AnalyzeScopes(a, &atoms, bodies, guard)
    return ParseUnit(
        atoms: atoms,
        lits: lits,
        line_table: line_table,
        bodies: bodies,
        classes: classes,
        scopes: scopes,
        diagnostics: diags,
        canonical_error: SelectCanonicalError(diags),
    )
}
