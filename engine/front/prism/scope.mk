// Why: Defines the mutable builder structures and dominance/scope helpers used during scope analysis and closure conversion.
// What: `StmtStep`, `DeclRecordMut`, `ScopeRecordMut`, `IdentUseSite`, `ChildBodyCreationSite`, `BodyScopeBuilder`, `DeclKey`, and `BindsInOrder`.
// How: Tracks statement dominance paths (`StmtStep`) for capture-by-value analysis, dynamic `eval`/`with` exposure flags, and stack-guarded tree walking.

// Statement dominance step used for capture-by-value analysis.
struct StmtStep {
    scope_id: u32
    stmt_ord: i32
    switch_case_id: i32
}

struct DeclRecordMut {
    decl_id: u32
    scope_id: u32
    name_atom: u32
    kind: DeclKind
    has_init: bool
    has_extra_write: bool
    is_hoisted_fn: bool
    is_for_per_iter: bool
    is_captured: bool
    // A capturing closure may be created before the binding's single write.
    not_by_value: bool
    exposed_to_dyn: bool
    is_annex_b_hoisted: bool
    annex_b_var_decl_id: u32
    decl_pos: u32
    // The top-level formal parameter (or catch parameter, 0) this binding is
    // a name of, -1 for any other binding: parameters are written in order.
    param_index: i32
    // Statement dominance coordinates at the binding's write (initializer):
    write_scope_id: u32
    write_path: []StmtStep
    storage: BindingStorage
    slot_index: u32
    has_tdz: bool
}

struct ScopeRecordMut {
    scope_id: u32
    parent_scope_id: i32
    kind: ScopeKind
    has_with: bool
    has_direct_eval: bool
    needs_static_desc: bool
    is_for_per_iter: bool
    opener: u64
    decl_ids: List[u32]
}

struct IdentUseSite {
    node_idx: u32
    name_atom: u32
    scope_id: u32
    is_write: bool
    // In the test or update clause of a `for (let ...)` loop: its own binding's
    // per-iteration copy is written there, not the copy a body closure captured.
    in_for_head: bool
    // The parameter element (its default included) the use is in, or -1 (`cur_param`).
    param_index: i32
    pos: u32
}

struct ChildBodyCreationSite {
    child_body_id: u32
    scope_id: u32
    is_hoisted_fn: bool
    in_init_decl_id: i32
    // The parameter whose element (its default included) creates the closure, or -1.
    param_index: i32
    create_path: []StmtStep
}

struct BodyScopeBuilder {
    body_id: u32
    parent_body_id: i32
    kind: FunctionKind
    strict: bool
    is_module: bool
    var_scope_id: u32
    lex_root_scope_id: u32
    scopes: List[ScopeRecordMut]
    decls: List[DeclRecordMut]
    // Bodies with more than InlineDecls entries index (scope id, atom).
    decl_index: Map[u64, u32]
    uses: List[IdentUseSite]
    child_creations: List[ChildBodyCreationSite]
    uses_dynenv: bool
    needs_eval_vars: bool
    has_direct_eval: bool
    has_sloppy_direct_eval: bool
    // Temporary traversal state:
    stmt_path: List[StmtStep]
    // The names the body's top-level lexical declarations bind, gathered at the
    // first block-level function that Annex B.3.2 may hoist.
    top_lexical: Set[u32]
    top_lexical_ready: bool
    // The unit's atom for `arguments` (NoAtom when the source never names it).
    arguments_atom: u32
    in_init_decl_id: i32
    // The parameter being walked (its names and defaults), or -1.
    cur_param: i32
    next_switch_case_id: i32
    guard: StackGuard
    depth: u32
    register_count: u32
    cell_count: u32
}

BodyScopeBuilder.New(a: &Arena, br: &BodyRecord, guard: StackGuard, arguments_atom: u32): OutOfMemory!BodyScopeBuilder from a {
    // Each IdentRef records one use during the scope walk. Count nodes
    // before interleaving name resolution with declaration and scope
    // storage, where each list growth can strand the previous buffer.
    var refs := 0
    var bindings := 0
    for node in br.nodes {
        if node.kind == NodeKind.IdentRef { refs += 1 }
        if node.kind == NodeKind.BindingIdent { bindings += 1 }
    }
    var scopes := List[ScopeRecordMut].New(a)
    root_kind := match br.kind {
        .Script { ScopeKind.Global }
        .Module { ScopeKind.Module }
        .StaticBlock { ScopeKind.StaticBlock }
        .ClassFieldInit { ScopeKind.Block }
        _ { if !br.has_simple_params { ScopeKind.Parameter } else { ScopeKind.Function } }
    }
    try scopes.Push(ScopeRecordMut(
        scope_id: 0,
        parent_scope_id: -1,
        kind: root_kind,
        has_with: false,
        has_direct_eval: false,
        needs_static_desc: false,
        is_for_per_iter: false,
        opener: NoOpener,
        decl_ids: List[u32].New(a),
    ))
    var var_scope_id: u32 = 0
    if !br.has_simple_params && (br.kind != FunctionKind.Script && br.kind != FunctionKind.Module &&
        br.kind != FunctionKind.StaticBlock && br.kind != FunctionKind.ClassFieldInit) {
        try scopes.Push(ScopeRecordMut(
            scope_id: 1,
            parent_scope_id: 0,
            kind: ScopeKind.Function,
            has_with: false,
            has_direct_eval: false,
            needs_static_desc: false,
            is_for_per_iter: false,
            opener: NoOpener,
            decl_ids: List[u32].New(a),
        ))
        var_scope_id = 1
    }
    return BodyScopeBuilder(
        body_id: br.body_id,
        parent_body_id: br.parent_body_id,
        kind: br.kind,
        strict: br.strict,
        // Only the top-level Module body's root scope binds ModuleBindings; nested functions/arrows
        // inside a module carry `br.is_module == true` for module syntax rules, not module-var storage.
        is_module: br.kind == FunctionKind.Module,
        var_scope_id: var_scope_id,
        lex_root_scope_id: var_scope_id,
        scopes: scopes,
        decls: try List[DeclRecordMut].WithCapacity(a, bindings),
        decl_index: Map[u64, u32].New(a),
        uses: try List[IdentUseSite].WithCapacity(a, refs),
        child_creations: List[ChildBodyCreationSite].New(a),
        uses_dynenv: br.has_with || br.has_sloppy_direct_eval,
        needs_eval_vars: br.has_sloppy_direct_eval && br.kind != FunctionKind.Script && br.kind != FunctionKind.Module,
        has_direct_eval: br.has_direct_eval,
        has_sloppy_direct_eval: br.has_sloppy_direct_eval,
        stmt_path: List[StmtStep].New(a),
        top_lexical: Set[u32].New(a),
        top_lexical_ready: false,
        arguments_atom: arguments_atom,
        in_init_decl_id: -1,
        cur_param: -1,
        next_switch_case_id: 1,
        guard: guard,
        depth: 0,
        register_count: 0,
        cell_count: 0,
    )
}

// Stack guard for the scope walkers, which recurse as deep as the AST: a long
// left-deep chain (`1 + 1 + ...`) is deep without deep parser recursion.
BodyScopeBuilder.Enter(mut self, pos: u32): ParseError!void {
    if self.guard.Exceeded(self.depth) {
        fail ParseError(kind: ParseErrorKind.StackOverflow, pos: pos, phase: ErrorPhase.Syntax)
    }
    self.depth += 1
}

// Opens a scope under `parent_id`, which the node `opener` (ScopeOpener) opens at run time.
BodyScopeBuilder.PushScope(mut self, a: &Arena into self, parent_id: u32, kind: ScopeKind, is_for_per_iter: bool, opener: u64): OutOfMemory!u32 {
    sid := Trunc[u32](self.scopes.Len())
    try self.scopes.Push(ScopeRecordMut(
        scope_id: sid,
        parent_scope_id: Trunc[i32](parent_id),
        kind: kind,
        has_with: kind == ScopeKind.With,
        has_direct_eval: false,
        needs_static_desc: false,
        is_for_per_iter: is_for_per_iter,
        opener: opener,
        decl_ids: List[u32].New(a),
    ))
    return sid
}

BodyScopeBuilder.SnapshotPath(&self, a: &Arena): OutOfMemory![]StmtStep from a {
    out := try a.Slice[StmtStep](self.stmt_path.Len())
    for i in 0..self.stmt_path.Len() {
        out[i] = self.stmt_path.Items()[i]
    }
    return out[..]
}

DeclKey(scope_id: u32, atom: u32): u64 {
    return (u64(scope_id) << 32) | u64(atom)
}

// Up to four declarations fit the first growth of a list. Search in
// source order so duplicates keep the first binding in both paths.
const InlineDecls: int = 4

BodyScopeBuilder.FindDeclInScope(&self, scope_id: u32, atom: u32): i32 {
    if self.decls.Len() <= InlineDecls {
        for i in 0..self.decls.Len() {
            d := &self.decls.Items()[i]
            if d.scope_id == scope_id && d.name_atom == atom { return Trunc[i32](i) }
        }
        return -1
    }
    key := DeclKey(scope_id, atom)
    if did := self.decl_index.Get(&key) {
        return Trunc[i32](*did)
    }
    return -1
}

BodyScopeBuilder.AddDecl(
    mut self,
    a: &Arena into self,
    scope_id: u32,
    atom: u32,
    kind: DeclKind,
    has_init: bool,
    is_hoisted_fn: bool,
    is_for_per_iter: bool,
    pos: u32,
    write_scope_id: u32,
    wpath: []StmtStep into self,
): OutOfMemory!u32 {
    if atom == NoAtom {
        return 0xFFFF_FFFF
    }
    // Check if `var` or `param` or sloppy fn already has a declaration in this scope.
    existing := self.FindDeclInScope(scope_id, atom)
    if existing >= 0 {
        ek := self.decls.Items()[int(existing)].kind
        // One binding per name and scope: `var` and function declarations
        // (Annex B.3.2.4: a sloppy block may repeat a function) merge into it.
        if (kind == DeclKind.Var && (ek == DeclKind.Var || ek == DeclKind.Param || ek == DeclKind.Function)) ||
            (kind == DeclKind.Function && (ek == DeclKind.Var || ek == DeclKind.Function || ek == DeclKind.Param)) {
            // A preceding var must not suppress the stronger checks for
            // a global function in GlobalDeclarationInstantiation.
            if kind == DeclKind.Function && ek == DeclKind.Var {
                self.decls.ItemsMut()[int(existing)].kind = DeclKind.Function
                self.decls.ItemsMut()[int(existing)].is_hoisted_fn = true
            }
            if has_init {
                self.decls.ItemsMut()[int(existing)].has_extra_write = true
            }
            return Trunc[u32](existing)
        }
        if kind == DeclKind.Param && ek == DeclKind.Param {
            return Trunc[u32](existing)
        }
    }
    did := Trunc[u32](self.decls.Len())
    has_tdz := match kind {
        .Let | .Const | .Using | .AwaitUsing | .Class | .SharedStruct { true }
        _ { false }
    }
    try self.decls.Push(DeclRecordMut(
        decl_id: did,
        scope_id: scope_id,
        name_atom: atom,
        kind: kind,
        has_init: has_init,
        has_extra_write: false,
        is_hoisted_fn: is_hoisted_fn,
        is_for_per_iter: is_for_per_iter,
        is_captured: false,
        not_by_value: false,
        exposed_to_dyn: false,
        is_annex_b_hoisted: false,
        annex_b_var_decl_id: 0xFFFF_FFFF,
        decl_pos: pos,
        param_index: self.cur_param,
        write_scope_id: write_scope_id,
        write_path: wpath,
        storage: if self.is_module && scope_id == self.var_scope_id { BindingStorage.ModuleBinding } else { BindingStorage.Register },
        slot_index: 0,
        has_tdz: has_tdz,
    ))
    try self.scopes.ItemsMut()[int(scope_id)].decl_ids.Push(did)
    // A name declared twice in one scope (an early error) keeps its first declaration.
    if self.decls.Len() == InlineDecls + 1 {
        for i in 0..InlineDecls {
            prev := &self.decls.Items()[i]
            _ = try self.decl_index.Ensure(DeclKey(prev.scope_id, prev.name_atom), prev.decl_id)
        }
    }
    if self.decls.Len() > InlineDecls {
        _ = try self.decl_index.Ensure(DeclKey(scope_id, atom), did)
    }
    _ = a
    return did
}

// Marks `start_scope_id` and every scope enclosing it in this body (parent
// bodies via the caller) as visible from a direct `eval` or a `with` body: each
// needs a static descriptor, and every binding it declares, before or after
// the site, is a cell (AssignStorage). A mark always reaches the body's root,
// so a scope marked already has marked ancestors and the walk stops there.
BodyScopeBuilder.MarkScopeExposedToDyn(mut self, start_scope_id: u32, is_eval: bool) {
    var cur := Trunc[i32](start_scope_id)
    for cur >= 0 && int(cur) < self.scopes.Len() {
        sc := mut self.scopes.ItemsMut()[int(cur)]
        if sc.needs_static_desc && (sc.has_direct_eval || !is_eval) {
            return
        }
        if is_eval {
            sc.has_direct_eval = true
        }
        // Global names are properties, and a `with` scope declares none.
        if sc.kind != ScopeKind.Global && sc.kind != ScopeKind.With {
            sc.needs_static_desc = true
        }
        cur = sc.parent_scope_id
    }
}

// Whether the body's formals are bound element by element: a non-simple list, which has its own
// variable scope (10.2.11 steps 20-21 and 26; a simple list has no expression to observe them).
BodyScopeBuilder.OrderedParams(&self): bool {
    return self.var_scope_id != 0
}

// Whether a binding of `kind` is created uninitialized and then bound element by element, so it
// has a TDZ that only its own or an earlier element can observe: a formal of a non-simple list
// (`ordered_params`) or a catch parameter (14.15.2 steps 3-4).
BindsInOrder(kind: DeclKind, ordered_params: bool): bool {
    return kind == DeclKind.CatchParam || (kind == DeclKind.Param && ordered_params)
}
