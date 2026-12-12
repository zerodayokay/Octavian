// Why: Implements pass 1 of scope analysis over statements, scopes, variable/function hoisting, Annex B.3.2 block functions, and loop iteration scopes.
// What: `ScopePreHoistStmtList`, `ScopeHoistFunction`, `ScopeWalkStmt`, `ScopeWalkSwitch`, `ScopeWalkTry`, `ScopeWalkVarDecl`, `ScopeWalkLexicalDecl`, `ScopeWalkClassDecl`, `ScopeWalkSharedStructDecl`, and `ScopeWalkFor`.
// How: Pre-hoists `var`, `function`, and `import` declarations per scope, models per-iteration `for (let/const/using ...)` scopes, and records statement-order paths for dominance analysis.

// Pre-registers hoisted declarations (`var`, top-level/block `FunctionDeclaration`, `import`) in `scope_id`.
ScopePreHoistStmtList(
    a: &Arena into sb,
    sb: mut BodyScopeBuilder,
    br: &BodyRecord,
    stmts: []u32,
    scope_id: u32,
    is_block_scope: bool,
): ParseResultError!void {
    for st in stmts {
        n := br.nodes[int(st)]
        match n.kind {
            .FunctionDecl { try ScopeHoistFunction(a, sb, br, n, scope_id, is_block_scope) }
            .VarDecl {
                entry_path := try sb.SnapshotPath(a)
                var ids := List[u32].New(a)
                try CollectDeclListIdents(br, n, mut ids)
                for id_idx in ids.Items() {
                    idn := br.nodes[int(id_idx)]
                    // A `var` starts undefined at the variable scope; its initializer is a later write.
                    _ = try sb.AddDecl(a, sb.var_scope_id, idn.a, DeclKind.Var, false, false, false, idn.pos, sb.var_scope_id, entry_path)
                }
            }
            .ImportDecl { try ScopeHoistImport(a, sb, br, n) }
            // A labelled `var` or (Annex B.3.1) function is declared like an unlabelled one.
            .LabelledStmt {
                var one: [1]u32 = [n.b]
                try ScopePreHoistStmtList(a, sb, br, &one, scope_id, is_block_scope)
            }
            .ExportDecl {
                decl_n := br.extra[int(n.a)]
                if decl_n != 0 {
                    var one: [1]u32 = [decl_n]
                    try ScopePreHoistStmtList(a, sb, br, &one, scope_id, is_block_scope)
                }
            }
            .ExportDefaultDecl {
                if br.nodes[int(n.a)].kind == NodeKind.FunctionDecl {
                    var one: [1]u32 = [n.a]
                    try ScopePreHoistStmtList(a, sb, br, &one, scope_id, is_block_scope)
                }
            }
            _ {}
        }
    }
}

// A function declaration: block-scoped in a block or module, else var-scoped;
// Annex B.3.2 also gives a sloppy block-level plain function a var binding.
ScopeHoistFunction(a: &Arena into sb, sb: mut BodyScopeBuilder, br: &BodyRecord, n: AstNode, scope_id: u32, is_block_scope: bool): ParseResultError!void {
    target_sc := if is_block_scope || br.is_module { scope_id } else { sb.var_scope_id }
    entry_path := try sb.SnapshotPath(a)
    did := try sb.AddDecl(a, target_sc, n.b, DeclKind.Function, true, true, false, n.pos, target_sc, entry_path)
    is_plain_fn := (n.flags & (NodeFlagAsync | NodeFlagGenerator)) == 0
    if !is_block_scope || br.strict || br.is_module || !is_plain_fn || did == 0xFFFF_FFFF {
        return
    }
    if try AnnexBHoistBlocked(a, sb, br, scope_id, n.b) {
        return
    }
    v_did := try sb.AddDecl(a, sb.var_scope_id, n.b, DeclKind.Var, false, false, false, n.pos, sb.var_scope_id, entry_path)
    sb.decls.ItemsMut()[int(did)].is_annex_b_hoisted = true
    sb.decls.ItemsMut()[int(did)].annex_b_var_decl_id = v_did
}

// Annex B.3.2.1 step ii (B.3.2.2 and B.3.2.3 alike; esid sec-web-compat-functiondeclarationinstantiation):
// the var binding is made only if replacing the function declaration with `var F` would not be an early
// error and F is not in parameterNames: no parameter, no `arguments` where the arguments object is made
// (10.2.11 step 22.f appends it to parameterNames), and no enclosing or top-level lexical declaration
// (textually anywhere) of the name. A function of an enclosing block is lexical there, so it blocks; a
// catch parameter that is that one name does not (B.3.4).
AnnexBHoistBlocked(a: &Arena into sb, sb: mut BodyScopeBuilder, br: &BodyRecord, scope_id: u32, atom: u32): OutOfMemory!bool {
    // Parameters are declared in scope 0 before any statement is walked.
    p := sb.FindDeclInScope(0, atom)
    if p >= 0 && sb.decls.Items()[int(p)].kind == DeclKind.Param {
        return true
    }
    // OCT: argumentsObjectNeeded is taken as true for every non-arrow function; a top-level function or
    // lexical declaration named `arguments` (which turns it off, 10.2.11 step 18) still blocks the hoist.
    if HasOwnArguments(br.kind) && atom == sb.arguments_atom {
        return true
    }
    var walk_s := Trunc[i32](scope_id)
    for walk_s >= 0 {
        is_vsc := Trunc[u32](walk_s) == sb.var_scope_id
        did := sb.FindDeclInScope(Trunc[u32](walk_s), atom)
        if did >= 0 {
            k := sb.decls.Items()[int(did)].kind
            allowed := match k {
                // The declaration itself, or a sloppy repeat of it in the same block (B.3.2.4).
                .Function { is_vsc || Trunc[u32](walk_s) == scope_id }
                .Var { is_vsc }
                .CatchParam { IsSimpleCatchScope(br, &sb.scopes.Items()[int(walk_s)]) }
                _ { false }
            }
            if !allowed {
                return true
            }
        }
        if is_vsc {
            break
        }
        walk_s = sb.scopes.Items()[int(walk_s)].parent_scope_id
    }
    // Top-level lexical declarations are registered only when walked, so their
    // names are gathered once per body, at its first block-level function.
    if !sb.top_lexical_ready {
        try CollectTopLexicalNames(br, mut sb.top_lexical)
        sb.top_lexical_ready = true
    }
    _ = a
    return sb.top_lexical.Has(&atom)
}

// Whether a body of `kind` has an arguments object of its own (10.2.11; arrows, class field
// initializers and static blocks take none, 15.7.1).
HasOwnArguments(kind: FunctionKind): bool {
    return match kind {
        .Script | .Module | .Eval | .Arrow | .AsyncArrow | .ClassFieldInit | .StaticBlock { false }
        _ { true }
    }
}

// Whether `sc` is the scope of a catch clause whose parameter is one name (B.3.4): its opener is the clause.
IsSimpleCatchScope(br: &BodyRecord, sc: &ScopeRecordMut): bool {
    if sc.kind != ScopeKind.Catch {
        return false
    }
    cn := br.nodes[int(Trunc[u32](sc.opener >> 1))]
    return cn.a != 0 && br.nodes[int(cn.a)].kind == NodeKind.BindingIdent
}

// The names the top-level `let`, `const`, `using` and class declarations of `br` bind.
CollectTopLexicalNames(br: &BodyRecord, out: mut Set[u32]): OutOfMemory!void {
    span := int(br.nodes[0].a)
    for k in 0..int(br.extra[span]) {
        rn := br.nodes[int(br.extra[span + 1 + k])]
        if rn.kind == NodeKind.ClassDecl || rn.kind == NodeKind.SharedStructDecl {
            _ = try out.Add(br.extra[int(rn.a)])
        } else if rn.kind == NodeKind.LexicalDecl {
            span_i := int(rn.a)
            for d in 0..int(br.extra[span_i]) {
                it := br.nodes[int(br.extra[span_i + 1 + d])]
                try CollectBoundNames(br.nodes, br.extra, it.a, out)
            }
        }
    }
}

// The binding identifiers of every declarator of a `var` or lexical declaration.
CollectDeclListIdents(br: &BodyRecord, n: AstNode, out: mut List[u32]): OutOfMemory!void {
    span_i := int(n.a)
    for k in 0..int(br.extra[span_i]) {
        it := br.nodes[int(br.extra[span_i + 1 + k])]
        try CollectPatternDeclIdents(br, it.a, out)
    }
}

ScopeHoistImport(a: &Arena into sb, sb: mut BodyScopeBuilder, br: &BodyRecord, n: AstNode): OutOfMemory!void {
    entry_path := try sb.SnapshotPath(a)
    ex_i := int(n.a)
    def_atom := br.extra[ex_i]
    ns_atom := br.extra[ex_i + 1]
    if def_atom != NoAtom {
        _ = try sb.AddDecl(a, sb.var_scope_id, def_atom, DeclKind.Import, true, false, false, n.pos, sb.var_scope_id, entry_path)
    }
    if ns_atom != NoAtom {
        _ = try sb.AddDecl(a, sb.var_scope_id, ns_atom, DeclKind.Import, true, false, false, n.pos, sb.var_scope_id, entry_path)
    }
    for k in 0..int(br.extra[ex_i + 3]) {
        spn := br.nodes[int(br.extra[ex_i + 4 + k])]
        if spn.b != NoAtom {
            _ = try sb.AddDecl(a, sb.var_scope_id, spn.b, DeclKind.Import, true, false, false, spn.pos, sb.var_scope_id, entry_path)
        }
    }
}

ScopeWalkStmt(
    a: &Arena into sb,
    sb: mut BodyScopeBuilder,
    br: &BodyRecord,
    stmt_idx: u32,
    scope_id: u32,
    stmt_ord: i32,
    switch_case_id: i32,
): ParseResultError!void {
    if stmt_idx == 0 || int(stmt_idx) >= br.nodes.Len() {
        return
    }
    n := br.nodes[int(stmt_idx)]
    try sb.Enter(n.pos)
    defer { sb.depth -= 1 }
    try sb.stmt_path.Push(StmtStep(scope_id: scope_id, stmt_ord: stmt_ord, switch_case_id: switch_case_id))
    defer { _ = sb.stmt_path.Pop() }
    match n.kind {
        .Block {
            blk_sc := try sb.PushScope(a, scope_id, ScopeKind.Block, false, ScopeOpener(stmt_idx, false))
            span_i := int(n.a)
            cnt := int(br.extra[span_i])
            stmts := br.extra[span_i + 1..span_i + 1 + cnt]
            try ScopePreHoistStmtList(a, sb, br, stmts, blk_sc, true)
            for k in 0..cnt {
                try ScopeWalkStmt(a, sb, br, stmts[k], blk_sc, Trunc[i32](k), 0)
            }
        }
        .ExprStmt { try ScopeWalkExpr(a, sb, br, n.a, scope_id) }
        .ReturnStmt | .ThrowStmt { try ScopeWalkExpr(a, sb, br, n.a, scope_id) }
        .IfStmt {
            try ScopeWalkExpr(a, sb, br, n.a, scope_id)
            ex_i := int(n.b)
            // Annex B.3.3: a function declaration in an `if` arm is in a block of its own.
            try ScopeWalkArm(a, sb, br, br.extra[ex_i], scope_id, ScopeKind.Block)
            if br.extra[ex_i + 1] != 0 {
                try ScopeWalkArm(a, sb, br, br.extra[ex_i + 1], scope_id, ScopeKind.Block)
            }
        }
        .WhileStmt {
            try ScopeWalkExpr(a, sb, br, n.a, scope_id)
            try ScopeWalkStmt(a, sb, br, n.b, scope_id, 0, 0)
        }
        .DoWhileStmt {
            try ScopeWalkStmt(a, sb, br, n.a, scope_id, 0, 0)
            try ScopeWalkExpr(a, sb, br, n.b, scope_id)
        }
        .WithStmt {
            try ScopeWalkExpr(a, sb, br, n.a, scope_id)
            // Every binding visible from the `with` body is named through the dynamic environment chain.
            sb.MarkScopeExposedToDyn(scope_id, false)
            try ScopeWalkArm(a, sb, br, n.b, scope_id, ScopeKind.With)
        }
        .LabelledStmt { try ScopeWalkStmt(a, sb, br, n.b, scope_id, stmt_ord, switch_case_id) }
        .SwitchStmt { try ScopeWalkSwitch(a, sb, br, stmt_idx, scope_id) }
        .TryStmt { try ScopeWalkTry(a, sb, br, n, scope_id) }
        .VarDecl { try ScopeWalkVarDecl(a, sb, br, n, scope_id) }
        .LexicalDecl { try ScopeWalkLexicalDecl(a, sb, br, n, scope_id) }
        .ClassDecl { try ScopeWalkClassDecl(a, sb, br, stmt_idx, scope_id) }
        .SharedStructDecl { try ScopeWalkSharedStructDecl(a, sb, br, stmt_idx, scope_id) }
        .FunctionDecl {
            // Created at scope entry, before any initializer of the scope runs.
            cpath := try sb.SnapshotPath(a)
            try sb.child_creations.Push(ChildBodyCreationSite(
                child_body_id: n.a,
                scope_id: scope_id,
                is_hoisted_fn: true,
                in_init_decl_id: -1,
                param_index: -1,
                create_path: cpath,
            ))
        }
        .ForStmt { try ScopeWalkFor(a, sb, br, stmt_idx, scope_id) }
        .ForInStmt | .ForOfStmt { try ScopeWalkForInOf(a, sb, br, stmt_idx, scope_id) }
        .ExportDecl {
            decl_n := br.extra[int(n.a)]
            if decl_n != 0 {
                try ScopeWalkStmt(a, sb, br, decl_n, scope_id, stmt_ord, switch_case_id)
            }
        }
        .ExportDefaultDecl {
            dn := br.nodes[int(n.a)]
            if dn.kind == NodeKind.FunctionDecl || dn.kind == NodeKind.ClassDecl {
                try ScopeWalkStmt(a, sb, br, n.a, scope_id, stmt_ord, switch_case_id)
            } else {
                try ScopeWalkExpr(a, sb, br, n.a, scope_id)
            }
        }
        _ {}
    }
}

// A statement in a scope of its own: an `if` arm, a `with` or loop body.
ScopeWalkArm(a: &Arena into sb, sb: mut BodyScopeBuilder, br: &BodyRecord, stmt: u32, parent: u32, kind: ScopeKind): ParseResultError!void {
    sc := try sb.PushScope(a, parent, kind, false, ScopeOpener(stmt, true))
    var one: [1]u32 = [stmt]
    try ScopePreHoistStmtList(a, sb, br, &one, sc, true)
    try ScopeWalkStmt(a, sb, br, stmt, sc, 0, 0)
}

// One block for every case; each case clause is a boundary the capture-by-value rule respects.
ScopeWalkSwitch(a: &Arena into sb, sb: mut BodyScopeBuilder, br: &BodyRecord, idx: u32, scope_id: u32): ParseResultError!void {
    n := br.nodes[int(idx)]
    try ScopeWalkExpr(a, sb, br, n.a, scope_id)
    sw_sc := try sb.PushScope(a, scope_id, ScopeKind.Block, false, ScopeOpener(idx, false))
    span_i := int(n.b)
    cnt := int(br.extra[span_i])
    for k in 0..cnt {
        cn := br.nodes[int(br.extra[span_i + 1 + k])]
        c_span := int(cn.b)
        try ScopePreHoistStmtList(a, sb, br, br.extra[c_span + 1..c_span + 1 + int(br.extra[c_span])], sw_sc, true)
    }
    for k in 0..cnt {
        cn := br.nodes[int(br.extra[span_i + 1 + k])]
        cid := sb.next_switch_case_id
        sb.next_switch_case_id += 1
        try ScopeWalkExpr(a, sb, br, cn.a, sw_sc)
        c_span := int(cn.b)
        for j in 0..int(br.extra[c_span]) {
            try ScopeWalkStmt(a, sb, br, br.extra[c_span + 1 + j], sw_sc, Trunc[i32](j), cid)
        }
    }
}

ScopeWalkTry(a: &Arena into sb, sb: mut BodyScopeBuilder, br: &BodyRecord, n: AstNode, scope_id: u32): ParseResultError!void {
    try ScopeWalkStmt(a, sb, br, n.a, scope_id, 0, 0)
    ex_i := int(n.b)
    catch_n := br.extra[ex_i]
    fin_n := br.extra[ex_i + 1]
    if catch_n != 0 {
        cn := br.nodes[int(catch_n)]
        c_sc := try sb.PushScope(a, scope_id, ScopeKind.Catch, false, ScopeOpener(catch_n, false))
        if cn.a != 0 {
            var cids := List[u32].New(a)
            try CollectPatternDeclIdents(br, cn.a, mut cids)
            cpath := try sb.SnapshotPath(a)
            // A closure in the parameter's defaults is made before its later names are bound.
            sb.cur_param = 0
            for id_idx in cids.Items() {
                idn := br.nodes[int(id_idx)]
                _ = try sb.AddDecl(a, c_sc, idn.a, DeclKind.CatchParam, true, false, false, idn.pos, c_sc, cpath)
            }
            try ScopeWalkPatternDefaults(a, sb, br, cn.a, c_sc)
            sb.cur_param = -1
        }
        try ScopeWalkStmt(a, sb, br, cn.b, c_sc, 0, 0)
    }
    if fin_n != 0 {
        try ScopeWalkStmt(a, sb, br, fin_n, scope_id, 1, 0)
    }
}

// The first initializer of a hoisted `var` is its write; any later one is an extra write.
ScopeWalkVarDecl(a: &Arena into sb, sb: mut BodyScopeBuilder, br: &BodyRecord, n: AstNode, scope_id: u32): ParseResultError!void {
    span_i := int(n.a)
    wpath := try sb.SnapshotPath(a)
    var ids := List[u32].New(a)
    for k in 0..int(br.extra[span_i]) {
        it := br.nodes[int(br.extra[span_i + 1 + k])]
        ids.Clear()
        try CollectPatternDeclIdents(br, it.a, mut ids)
        for id_idx in ids.Items() {
            idn := br.nodes[int(id_idx)]
            var did := sb.FindDeclInScope(sb.var_scope_id, idn.a)
            if did < 0 {
                // A `var` that is a loop body or a labelled statement, which no list pre-hoists.
                did = Trunc[i32](try sb.AddDecl(a, sb.var_scope_id, idn.a, DeclKind.Var, false, false, false, idn.pos, sb.var_scope_id, wpath))
            }
            if did >= 0 && it.b != 0 {
                d := mut sb.decls.ItemsMut()[int(did)]
                if !d.has_init && d.kind == DeclKind.Var {
                    d.has_init = true
                    d.write_scope_id = scope_id
                    d.write_path = wpath
                } else {
                    d.has_extra_write = true
                }
            }
        }
        try ScopeWalkPatternDefaults(a, sb, br, it.a, scope_id)
        if it.b != 0 {
            init_decl := if ids.Len() == 1 { sb.FindDeclInScope(sb.var_scope_id, br.nodes[int(ids.Items()[0])].a) } else { -1 }
            try ScopeWalkInitializer(a, sb, br, it.b, scope_id, init_decl)
        }
    }
}

// Walks an initializer, recording that closures created in it are created inside `decl`'s own initializer.
ScopeWalkInitializer(a: &Arena into sb, sb: mut BodyScopeBuilder, br: &BodyRecord, init: u32, scope_id: u32, decl: i32): ParseResultError!void {
    prev_init := sb.in_init_decl_id
    if decl >= 0 {
        sb.in_init_decl_id = decl
    }
    try ScopeWalkExpr(a, sb, br, init, scope_id)
    sb.in_init_decl_id = prev_init
}

ScopeWalkLexicalDecl(a: &Arena into sb, sb: mut BodyScopeBuilder, br: &BodyRecord, n: AstNode, scope_id: u32): ParseResultError!void {
    dkind := if (n.flags & NodeFlagUsing) != 0 {
        if (n.flags & NodeFlagAsync) != 0 { DeclKind.AwaitUsing } else { DeclKind.Using }
    } else if (n.flags & NodeFlagConst) != 0 {
        DeclKind.Const
    } else {
        DeclKind.Let
    }
    span_i := int(n.a)
    wpath := try sb.SnapshotPath(a)
    // A `for (let ...)` binding is written by each iteration's copy (CreatePerIterationEnvironment).
    is_per_iter := sb.scopes.Items()[int(scope_id)].is_for_per_iter
    var ids := List[u32].New(a)
    for k in 0..int(br.extra[span_i]) {
        it := br.nodes[int(br.extra[span_i + 1 + k])]
        ids.Clear()
        try CollectPatternDeclIdents(br, it.a, mut ids)
        var first_did: i32 = -1
        for id_idx in ids.Items() {
            idn := br.nodes[int(id_idx)]
            did := try sb.AddDecl(a, scope_id, idn.a, dkind, it.b != 0 || is_per_iter, false, is_per_iter, idn.pos, scope_id, wpath)
            if first_did < 0 {
                first_did = Trunc[i32](did)
            }
        }
        try ScopeWalkPatternDefaults(a, sb, br, it.a, scope_id)
        if it.b != 0 {
            try ScopeWalkInitializer(a, sb, br, it.b, scope_id, if ids.Len() == 1 { first_did } else { -1 })
        }
    }
}

// A class declaration binds its name in the enclosing scope and, immutably, in the class scope (15.7.14).
ScopeWalkClassDecl(a: &Arena into sb, sb: mut BodyScopeBuilder, br: &BodyRecord, idx: u32, scope_id: u32): ParseResultError!void {
    n := br.nodes[int(idx)]
    name_atom := br.extra[int(n.a)]
    if name_atom != NoAtom {
        wpath := try sb.SnapshotPath(a)
        _ = try sb.AddDecl(a, scope_id, name_atom, DeclKind.Class, true, false, false, n.pos, scope_id, wpath)
    }
    try ScopeWalkClassDefinition(a, sb, br, idx, scope_id)
}

// ECMA-262 15.7.14 ClassDefinitionEvaluation steps 3-6. The inner name is
// immutable. It shadows the outer binding even in the extends expression.
ScopeWalkClassDefinition(a: &Arena into sb, sb: mut BodyScopeBuilder, br: &BodyRecord, idx: u32, scope_id: u32): ParseResultError!void {
    n := br.nodes[int(idx)]
    ex_i := int(n.a)
    name_atom := br.extra[ex_i]
    super_expr := br.extra[ex_i + 1]
    cls_scope := try sb.PushScope(a, scope_id, ScopeKind.Class, false, ScopeOpener(idx, false))
    var binding: i32 = -1
    if name_atom != NoAtom {
        wpath := try sb.SnapshotPath(a)
        inner := try sb.AddDecl(a, cls_scope, name_atom, DeclKind.Const, true, false, false, n.pos, cls_scope, wpath)
        binding = Trunc[i32](inner)
    }
    if super_expr != 0 {
        try ScopeWalkInitializer(a, sb, br, super_expr, cls_scope, binding)
    }
    for k in 0..int(br.extra[ex_i + 2]) {
        try ScopeWalkClassElem(a, sb, br, br.extra[ex_i + 3 + k], cls_scope)
    }
}

ScopeWalkSharedStructDecl(a: &Arena into sb, sb: mut BodyScopeBuilder, br: &BodyRecord, idx: u32, scope_id: u32): ParseResultError!void {
    n := br.nodes[int(idx)]
    ex_i := int(n.a)
    name_atom := br.extra[ex_i]
    super_expr := br.extra[ex_i + 1]
    wpath := try sb.SnapshotPath(a)
    s_did := try sb.AddDecl(a, scope_id, name_atom, DeclKind.SharedStruct, true, false, false, n.pos, scope_id, wpath)
    if super_expr != 0 {
        try ScopeWalkInitializer(a, sb, br, super_expr, scope_id, Trunc[i32](s_did))
    }
    for k in 0..int(br.extra[ex_i + 2]) {
        fn_node := br.nodes[int(br.extra[ex_i + 3 + k])]
        if (fn_node.flags & NodeFlagComputed) != 0 {
            try ScopeWalkExpr(a, sb, br, fn_node.a, scope_id)
        }
        if fn_node.b != 0 {
            try ScopeWalkExpr(a, sb, br, fn_node.b, scope_id)
        }
    }
}

ScopeWalkFor(a: &Arena into sb, sb: mut BodyScopeBuilder, br: &BodyRecord, idx: u32, scope_id: u32): ParseResultError!void {
    n := br.nodes[int(idx)]
    ex_i := int(n.a)
    init_n := br.extra[ex_i]
    test_n := br.extra[ex_i + 1]
    upd_n := br.extra[ex_i + 2]
    body_n := br.extra[ex_i + 3]
    is_lex_init := init_n != 0 && br.nodes[int(init_n)].kind == NodeKind.LexicalDecl
    f_sc := try sb.PushScope(a, scope_id, ScopeKind.Block, is_lex_init, ScopeOpener(idx, false))
    if init_n != 0 {
        if br.nodes[int(init_n)].kind == NodeKind.VarDecl || is_lex_init {
            var one_i: [1]u32 = [init_n]
            try ScopePreHoistStmtList(a, sb, br, &one_i, f_sc, true)
            try ScopeWalkStmt(a, sb, br, init_n, f_sc, 0, 0)
        } else {
            try ScopeWalkExpr(a, sb, br, init_n, f_sc)
        }
    }
    head_uses := sb.uses.Len()
    try ScopeWalkExpr(a, sb, br, test_n, f_sc)
    try ScopeWalkExpr(a, sb, br, upd_n, f_sc)
    if is_lex_init {
        for ui in head_uses..sb.uses.Len() {
            sb.uses.ItemsMut()[ui].in_for_head = true
        }
    }
    var one_b: [1]u32 = [body_n]
    try ScopePreHoistStmtList(a, sb, br, &one_b, f_sc, true)
    try ScopeWalkStmt(a, sb, br, body_n, f_sc, 1, 0)
}

ScopeWalkForInOf(a: &Arena into sb, sb: mut BodyScopeBuilder, br: &BodyRecord, idx: u32, scope_id: u32): ParseResultError!void {
    n := br.nodes[int(idx)]
    ex_i := int(n.a)
    lhs_n := br.extra[ex_i]
    rhs_n := br.extra[ex_i + 1]
    body_n := br.extra[ex_i + 2]
    ln := br.nodes[int(lhs_n)]
    is_lex_lhs := ln.kind == NodeKind.LexicalDecl
    f_sc := try sb.PushScope(a, scope_id, ScopeKind.Block, is_lex_lhs, ScopeOpener(idx, false))
    if is_lex_lhs || ln.kind == NodeKind.VarDecl {
        var one_l: [1]u32 = [lhs_n]
        try ScopePreHoistStmtList(a, sb, br, &one_l, f_sc, true)
        try ScopeWalkStmt(a, sb, br, lhs_n, f_sc, 0, 0)
    } else {
        try ScopeWalkWriteTarget(a, sb, br, lhs_n, f_sc)
    }
    // ForIn/OfHeadEvaluation (14.7.5.6) creates uninitialized bindings
    // before evaluating the RHS. A closure here retains these initial cells.
    try ScopeWalkExpr(a, sb, br, rhs_n, if is_lex_lhs { f_sc } else { scope_id })
    var one_b: [1]u32 = [body_n]
    try ScopePreHoistStmtList(a, sb, br, &one_b, f_sc, true)
    try ScopeWalkStmt(a, sb, br, body_n, f_sc, 1, 0)
}
