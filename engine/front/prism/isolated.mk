// Why: Statically verifies whether a parsed function body satisfies agent isolation rules for safe cross-agent dispatch.
// What: `IsolatedRejectReason`, `IsolatedDiagnostic`, `IsolatedRejected`, `IsolatedError`, `IsolatedCaptureInfo`, `IsolatedAnalysis`, and `CheckIsolatedBody`.
// How: Traverses the target body subtree and its `BodyScope` resolutions, rejecting constructors, `eval`, `with`, `super`, `import.meta`, dynamic `import()`, outer lexical `this`/`arguments`/`new.target`, and mutable free variables while collecting immutable/import captures.

/// Reason Prism's static `isolated(f)` check rejects a function body.
export enum IsolatedRejectReason {
    /// Target body is not a function/arrow/method body (`Script`, `Module`, etc.).
    NotFunctionBody
    /// Class constructor cannot be isolated.
    ClassConstructor
    /// Direct `eval(...)` anywhere in `f`.
    DirectEval
    /// `with (...)` statement anywhere in `f`.
    WithStatement
    /// `super` access or call anywhere in `f`.
    SuperReference
    /// Lexical `this` captured by an arrow function from an enclosing function.
    LexicalThisInArrow
    /// Lexical `arguments` captured by an arrow function from an enclosing function.
    LexicalArgumentsInArrow
    /// Lexical `new.target` captured by an arrow function from an enclosing function.
    LexicalNewTargetInArrow
    /// `import.meta` anywhere in `f`.
    ImportMeta
    /// Dynamic `import(...)` anywhere in `f`.
    DynamicImport
    /// Mutable free variable (`let`, `var`, parameter, catch binding) captured by `f`.
    MutableFreeVar
    /// Write to a free outer binding inside `f`.
    WriteToFreeVar
    /// Free private identifier `#x` from an enclosing class.
    OuterPrivateName
    /// Dynamic scope capture (`with` / sloppy `eval` enclosing `f`).
    DynamicScopeCapture
}

/// Diagnostic explaining why `CheckIsolatedBody` rejected a function.
export struct IsolatedDiagnostic {
    export reason: IsolatedRejectReason
    export name_atom: u32
    export pos: u32
}

/// Error returned when `CheckIsolatedBody` rejects a function.
export error IsolatedRejected(diag: IsolatedDiagnostic)

/// Combined error set for `CheckIsolatedBody`.
export type IsolatedError = OutOfMemory | IsolatedRejected

/// One accepted free capture (outer `const`/`function`/`class` or module `import` binding) referenced by `f`.
export struct IsolatedCaptureInfo {
    export name_atom: u32
    export is_import: bool
    export decl_body_id: u32
    export decl_kind: DeclKind
    export import_spec_lit: u32
    export import_exported_atom: u32
    export import_is_default: bool
    export import_is_namespace: bool
}

/// Static analysis summary of a function accepted for `isolated(f)`.
export struct IsolatedAnalysis {
    export body_id: u32
    export captures: []IsolatedCaptureInfo
    export import_specs: []u32
}

/// Formats a `TypeError`-compatible reason message naming the offending binding/construct.
export IsolatedDiagnostic.FormatReason(&self, a: &Arena, atoms: &AtomTable): OutOfMemory!str from a {
    name := if self.name_atom != NoAtom { atoms.Name(self.name_atom) } else { "" }
    return match self.reason {
        .NotFunctionBody { "isolated: argument must be a function" }
        .ClassConstructor { "isolated: class constructor cannot be isolated" }
        .DirectEval { "isolated: function contains direct eval" }
        .WithStatement { "isolated: function contains with statement" }
        .SuperReference { "isolated: function references super" }
        .LexicalThisInArrow { "isolated: arrow function captures lexical this" }
        .LexicalArgumentsInArrow { "isolated: arrow function captures lexical arguments" }
        .LexicalNewTargetInArrow { "isolated: arrow function captures lexical new.target" }
        .ImportMeta { "isolated: function contains import.meta" }
        .DynamicImport { "isolated: function contains dynamic import()" }
        .MutableFreeVar {
            if name.Len() > 0 {
                try a.Fmt("isolated: captures mutable free variable '{n}'", (n: name))
            } else {
                "isolated: captures mutable free variable"
            }
        }
        .WriteToFreeVar {
            if name.Len() > 0 {
                try a.Fmt("isolated: mutates free variable '{n}'", (n: name))
            } else {
                "isolated: mutates free variable"
            }
        }
        .OuterPrivateName { "isolated: captures outer class private name" }
        .DynamicScopeCapture { "isolated: function is enclosed by dynamic scope" }
    }
}

struct ImportBindingSource {
    local_atom: u32
    spec_lit: u32
    exported_atom: u32
    is_default: bool
    is_namespace: bool
}

// Collects module `ImportDecl` specifiers keyed by `local_atom` from root body 0.
CollectModuleImportSources(a: &Arena, unit: &ParseUnit): OutOfMemory!Map[u32, ImportBindingSource] from a {
    var out := Map[u32, ImportBindingSource].New(a)
    if unit.bodies.Len() == 0 {
        return out
    }
    root := &unit.bodies[0]
    for node in root.nodes {
        if node.kind != NodeKind.ImportDecl {
            continue
        }
        ex := int(node.a)
        if ex + 3 >= root.extra.Len() {
            continue
        }
        def_atom := root.extra[ex]
        ns_atom := root.extra[ex + 1]
        spec_lit := root.extra[ex + 2]
        spec_count := int(root.extra[ex + 3])
        if def_atom != NoAtom {
            try out.Set(def_atom, ImportBindingSource(
                local_atom: def_atom,
                spec_lit: spec_lit,
                exported_atom: NoAtom,
                is_default: true,
                is_namespace: false,
            ))
        }
        if ns_atom != NoAtom {
            try out.Set(ns_atom, ImportBindingSource(
                local_atom: ns_atom,
                spec_lit: spec_lit,
                exported_atom: NoAtom,
                is_default: false,
                is_namespace: true,
            ))
        }
        for k in 0..spec_count {
            if ex + 4 + k >= root.extra.Len() {
                break
            }
            snode := root.nodes[int(root.extra[ex + 4 + k])]
            if snode.kind == NodeKind.ImportSpecifier && snode.b != NoAtom {
                try out.Set(snode.b, ImportBindingSource(
                    local_atom: snode.b,
                    spec_lit: spec_lit,
                    exported_atom: snode.a,
                    is_default: false,
                    is_namespace: false,
                ))
            }
        }
    }
    return out
}

struct BodyVisit {
    body_id: u32
    has_local_non_arrow: bool
}

/// Checks whether `body_id` in `unit` satisfies all static `isolated(f)` rules:
/// - rejects class constructors, `eval`, `with`, `super`, `import.meta`, dynamic `import()`,
///   lexical `this`/`arguments`/`new.target` captured by an arrow from outside `f`,
///   and any free `let`/`var`/parameter/`catch` variable;
/// - classifies accepted free captures into outer `const`/`function`/`class` bindings and module `import` bindings.
export CheckIsolatedBody(a: &Arena, unit: &ParseUnit, body_id: u32): IsolatedError!IsolatedAnalysis from a {
    n := unit.bodies.Len()
    if int(body_id) >= n || unit.scopes.Len() != n {
        fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.NotFunctionBody, name_atom: NoAtom, pos: 0))
    }
    root_br := &unit.bodies[int(body_id)]
    match root_br.kind {
        .Script | .Module | .StaticBlock | .ClassFieldInit {
            fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.NotFunctionBody, name_atom: NoAtom, pos: root_br.start_pos))
        }
        .ClassConstructor | .DerivedConstructor {
            fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.ClassConstructor, name_atom: root_br.name_atom, pos: root_br.start_pos))
        }
        _ {}
    }

    // Build parent -> children adjacency and mark the entire subtree rooted at `body_id`.
    in_subtree := try a.Slice[bool](n)
    for i in 0..n {
        in_subtree[i] = false
    }
    in_subtree[int(body_id)] = true

    var queue := List[BodyVisit].New(a)
    try queue.Push(BodyVisit(body_id: body_id, has_local_non_arrow: false))
    var q_idx := 0
    for q_idx < queue.Len() {
        cur := queue.Items()[q_idx]
        q_idx += 1
        cur_br := &unit.bodies[int(cur.body_id)]
        child_has_non_arrow := cur.has_local_non_arrow || !cur_br.kind.IsArrow()
        for ci in 0..n {
            if unit.bodies[ci].parent_body_id == Trunc[i32](cur.body_id) {
                in_subtree[ci] = true
                try queue.Push(BodyVisit(body_id: Trunc[u32](Cast[u64](ci)), has_local_non_arrow: child_has_non_arrow))
            }
        }
    }

    import_sources := try CollectModuleImportSources(a, unit)
    var captures := List[IsolatedCaptureInfo].New(a)
    var seen_cap := Map[u64, bool].New(a)
    var import_specs := List[u32].New(a)
    var seen_specs := Set[u32].New(a)

    for visit in queue.Items() {
        bi := int(visit.body_id)
        br := &unit.bodies[bi]
        bs := &unit.scopes[bi]

        if br.has_direct_eval {
            fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.DirectEval, name_atom: NoAtom, pos: br.start_pos))
        }
        if br.has_with || bs.uses_dynenv {
            fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.WithStatement, name_atom: NoAtom, pos: br.start_pos))
        }
        if br.uses_super_prop || br.uses_super_call || bs.captures_super {
            fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.SuperReference, name_atom: NoAtom, pos: br.start_pos))
        }
        if br.kind.IsArrow() && !visit.has_local_non_arrow {
            if br.uses_this || bs.captures_derived_this {
                fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.LexicalThisInArrow, name_atom: NoAtom, pos: br.start_pos))
            }
            if br.uses_new_target || bs.captures_new_target {
                fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.LexicalNewTargetInArrow, name_atom: NoAtom, pos: br.start_pos))
            }
            if bs.captures_arguments {
                fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.LexicalArgumentsInArrow, name_atom: NoAtom, pos: br.start_pos))
            }
        }

        for node in br.nodes {
            match node.kind {
                .WithStmt {
                    fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.WithStatement, name_atom: NoAtom, pos: node.pos))
                }
                .SuperExpr {
                    fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.SuperReference, name_atom: NoAtom, pos: node.pos))
                }
                .MetaProperty {
                    if node.a == 1 {
                        fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.ImportMeta, name_atom: NoAtom, pos: node.pos))
                    }
                    if node.a == 0 && br.kind.IsArrow() && !visit.has_local_non_arrow {
                        fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.LexicalNewTargetInArrow, name_atom: NoAtom, pos: node.pos))
                    }
                }
                .DynamicImport {
                    fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.DynamicImport, name_atom: NoAtom, pos: node.pos))
                }
                .CallExpr {
                    if (node.flags & NodeFlagDirectEval) != 0 {
                        fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.DirectEval, name_atom: NoAtom, pos: node.pos))
                    }
                }
                _ {}
            }
        }

        for pu in br.private_uses {
            if pu.class_idx >= 0 && int(pu.class_idx) < unit.classes.Len() {
                owner_b := int(unit.classes[int(pu.class_idx)].owner_body_id)
                if !in_subtree[owner_b] {
                    fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.OuterPrivateName, name_atom: pu.name_atom, pos: pu.pos))
                }
            }
        }

        for r in bs.resolutions {
            if r.kind == ResolutionKind.Global {
                continue
            }
            if r.kind == ResolutionKind.Dynamic {
                fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.DynamicScopeCapture, name_atom: r.name_atom, pos: br.nodes[int(r.node_idx)].pos))
            }
            if r.decl_body_id < 0 || int(r.decl_body_id) >= n {
                continue
            }
            if in_subtree[int(r.decl_body_id)] {
                continue
            }
            use_pos := br.nodes[int(r.node_idx)].pos
            if r.is_write {
                fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.WriteToFreeVar, name_atom: r.name_atom, pos: use_pos))
            }
            if r.decl_kind == DeclKind.Import {
                key := (u64(1) << 63) | (u64(Trunc[u32](r.decl_body_id)) << 32) | u64(r.name_atom)
                if !seen_cap.Has(&key) {
                    try seen_cap.Set(key, true)
                    var spec_lit: u32 = 0
                    var exp_atom: u32 = NoAtom
                    var is_def := false
                    var is_ns := false
                    if src := import_sources.Get(&r.name_atom) {
                        spec_lit = src.spec_lit
                        exp_atom = src.exported_atom
                        is_def = src.is_default
                        is_ns = src.is_namespace
                        if !seen_specs.Has(&spec_lit) {
                            _ = try seen_specs.Add(spec_lit)
                            try import_specs.Push(spec_lit)
                        }
                    }
                    try captures.Push(IsolatedCaptureInfo(
                        name_atom: r.name_atom,
                        is_import: true,
                        decl_body_id: Trunc[u32](r.decl_body_id),
                        decl_kind: r.decl_kind,
                        import_spec_lit: spec_lit,
                        import_exported_atom: exp_atom,
                        import_is_default: is_def,
                        import_is_namespace: is_ns,
                    ))
                }
                continue
            }
            match r.decl_kind {
                .Const | .Using | .AwaitUsing | .Function | .FunctionName | .Class | .SharedStruct {
                    key := (u64(Trunc[u32](r.decl_body_id)) << 32) | u64(r.name_atom)
                    if !seen_cap.Has(&key) {
                        try seen_cap.Set(key, true)
                        try captures.Push(IsolatedCaptureInfo(
                            name_atom: r.name_atom,
                            is_import: false,
                            decl_body_id: Trunc[u32](r.decl_body_id),
                            decl_kind: r.decl_kind,
                            import_spec_lit: 0,
                            import_exported_atom: NoAtom,
                            import_is_default: false,
                            import_is_namespace: false,
                        ))
                    }
                }
                _ {
                    fail IsolatedRejected(diag: IsolatedDiagnostic(reason: IsolatedRejectReason.MutableFreeVar, name_atom: r.name_atom, pos: use_pos))
                }
            }
        }
    }

    return IsolatedAnalysis(
        body_id: body_id,
        captures: captures.Done()[..],
        import_specs: import_specs.Done()[..],
    )
}
