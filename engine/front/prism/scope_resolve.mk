// Why: Executes cross-body scope resolution, dynamic `eval`/`with` propagation, capture-by-value dominance checks, `arguments`/`this` modes, and `ScopeDescriptor` construction.
// What: `AnalyzeScopes`, `BuildBodyScope`, `ResolveUses`, `MarkCapturesNotByValue`, `WriteDominatesCreation`, `ComputeBodyModes`, `BodyScopeBuilder.AssignStorage`, and `BuildBodyScopes`.
// How: Binds every identifier use once, promotes bindings visible to `eval`/`with` or mutated after closure creation to `Cell`, builds transitive capture chains, and outputs immutable `BodyScope` records.

// Where a body is created in its parent: the parent body and the index of the
// creation site in the parent's `child_creations`, or -1 for the root.
struct CreationSite {
    parent: i32
    cc: i32
}

// One name use bound to its declaration. `via` is the child of `body` through
// which the walk entered `body` (the closure that captures), or -1 for a local use.
struct UseRes {
    body: i32
    decl: i32
    via: i32
    crossed_dyn: bool
}

// What a body's `this`, `arguments`, `new.target` and `super` resolve to.
struct BodyModes {
    args: ArgumentsMode
    this: ThisMode
    cap_derived_this: bool
    cap_args: bool
    cap_new_target: bool
    cap_super: bool
}

// Runs scope analysis, closure conversion, capture-by-value analysis, `arguments`
// and `this` mode selection, Annex B.3.2 hoisting, and `with` / direct `eval` descriptors.
AnalyzeScopes(a: &Arena, atoms: &AtomTable, bodies: []BodyRecord, guard: StackGuard): ParseResultError![]BodyScope from a {
    // Only the frozen descriptors and resolutions survive parsing. Return
    // the scope builders and name lookup tables before emitting bytecode.
    if bodies.Len() == 1 {
        return try AnalyzeWithScratch(a, a, atoms, bodies, guard)
    }
    var scratch := try a.Sub()
    defer scratch.Free()
    return try AnalyzeWithScratch(a, &scratch, atoms, bodies, guard)
}

AnalyzeWithScratch(dest: &Arena, a: &Arena, atoms: &AtomTable, bodies: []BodyRecord, guard: StackGuard): ParseResultError![]BodyScope from dest {
    var sbs := try List[BodyScopeBuilder].WithCapacity(a, bodies.Len())
    arguments_atom := atoms.Lookup("arguments")
    for bi in 0..bodies.Len() {
        try sbs.Push(try BodyScopeBuilder.New(a, &bodies[bi], guard, arguments_atom))
        try BuildBodyScope(a, mut sbs.ItemsMut()[bi], &bodies[bi])
    }
    sites := try IndexCreationSites(a, sbs.Items())
    PropagateDynamicScopes(mut sbs, bodies, sites)
    try DeclareFunctionNames(a, mut sbs, bodies, arguments_atom)
    res := try ResolveUses(a, mut sbs, sites)
    MarkCapturesNotByValue(mut sbs, res, sites)
    modes := try ComputeBodyModes(a, bodies, mut sbs, atoms)
    for bi in 0..sbs.Len() {
        sbs.ItemsMut()[bi].AssignStorage(bodies[bi].kind == FunctionKind.Eval && !bodies[bi].strict)
    }
    return try BuildBodyScopes(dest, a, bodies, sbs.Items(), res, modes)
}

// Pass 1 for one body: parameters, hoisted declarations, then the statements in order.
BuildBodyScope(a: &Arena into sb, sb: mut BodyScopeBuilder, br: &BodyRecord): ParseResultError!void {
    if br.params_node != 0 {
        pn := br.nodes[int(br.params_node)]
        no_path := try a.Slice[StmtStep](0)
        var ids := List[u32].New(a)
        for k in 0..int(pn.b) {
            pel := br.extra[int(pn.a) + k]
            ids.Clear()
            try CollectPatternDeclIdents(br, pel, mut ids)
            // Parameters are bound left to right (10.2.11 step 26): a closure in
            // one parameter's element sees only the earlier ones written.
            sb.cur_param = Trunc[i32](k)
            for pi in ids.Items() {
                idn := br.nodes[int(pi)]
                _ = try sb.AddDecl(a, 0, idn.a, DeclKind.Param, true, false, false, idn.pos, 0, no_path[..])
            }
            try ScopeWalkPatternDefaults(a, sb, br, pel, 0)
        }
        sb.cur_param = -1
    }
    prog := br.nodes[0]
    span_i := int(prog.a)
    cnt := int(br.extra[span_i])
    stmts := br.extra[span_i + 1..span_i + 1 + cnt]
    try ScopePreHoistStmtList(a, sb, br, stmts, sb.var_scope_id, false)
    for k in 0..cnt {
        try ScopeWalkStmt(a, sb, br, stmts[k], sb.lex_root_scope_id, Trunc[i32](k), 0)
    }
}

// Maps every body to its creation site, so the walks outward never search.
IndexCreationSites(a: &Arena, sbs: []BodyScopeBuilder): OutOfMemory![]CreationSite from a {
    sites := try a.Slice[CreationSite](sbs.Len())
    for i in 0..sbs.Len() {
        sites[i] = CreationSite(parent: -1, cc: -1)
    }
    for pi in 0..sbs.Len() {
        ccs := sbs[pi].child_creations.Items()
        for ci in 0..ccs.Len() {
            child := int(ccs[ci].child_body_id)
            if child < sites.Len() {
                sites[child] = CreationSite(parent: Trunc[i32](pi), cc: Trunc[i32](ci))
            }
        }
    }
    return sites[..]
}

// The scope of `parent` in which body `child` is created (0 if unknown).
CreationScope(sbs: []BodyScopeBuilder, sites: []CreationSite, child: int): i32 {
    s := sites[child]
    if s.parent < 0 {
        return 0
    }
    return Trunc[i32](sbs[int(s.parent)].child_creations.Items()[int(s.cc)].scope_id)
}

// Pass 2 (Eval and with): every scope visible from a direct `eval` or
// enclosing a `with` keeps its bindings in cells named by a static descriptor,
// and a body nested in a `with` or sloppy-`eval` body resolves through `dynenv`.
PropagateDynamicScopes(sbs: mut List[BodyScopeBuilder], bodies: []BodyRecord, sites: []CreationSite) {
    for bi in 0..sbs.Len() {
        is_eval := sbs.Items()[bi].has_direct_eval
        if is_eval || bodies[bi].has_with {
            ExposeEnclosingScopes(sbs, sites, bi, is_eval)
        }
    }
    // Bodies are numbered parent before child, except arrows re-parented to an
    // enclosing arrow's parameters; the ancestor walk does not depend on order.
    for bi in 0..sbs.Len() {
        if !sbs.Items()[bi].uses_dynenv && IsNestedInDynamic(sbs.Items(), sites, bi) {
            sbs.ItemsMut()[bi].uses_dynenv = true
        }
    }
}

ExposeEnclosingScopes(sbs: mut List[BodyScopeBuilder], sites: []CreationSite, start: int, is_eval: bool) {
    var child := start
    for sites[child].parent >= 0 {
        sc := CreationScope(sbs.Items(), sites, child)
        p := int(sites[child].parent)
        sbs.ItemsMut()[p].MarkScopeExposedToDyn(Trunc[u32](sc), is_eval)
        child = p
    }
}

// True iff an enclosing body uses `dynenv`, or `body` is created inside a `with` scope of an ancestor.
IsNestedInDynamic(sbs: []BodyScopeBuilder, sites: []CreationSite, body: int): bool {
    var child := body
    for sites[child].parent >= 0 {
        p := int(sites[child].parent)
        psb := &sbs[p]
        if psb.uses_dynenv {
            return true
        }
        var sc := CreationScope(sbs, sites, child)
        for sc >= 0 && int(sc) < psb.scopes.Len() {
            if psb.scopes.Items()[int(sc)].has_with {
                return true
            }
            sc = psb.scopes.Items()[int(sc)].parent_scope_id
        }
        child = p
    }
    return false
}

// Walks from `scope` of `body` outward across enclosing bodies to the declaration of `atom`.
ResolveName(sbs: []BodyScopeBuilder, sites: []CreationSite, body: int, start_scope: u32, atom: u32): UseRes {
    var b := body
    var sc := Trunc[i32](start_scope)
    var via: i32 = -1
    var crossed := false
    for {
        sb := &sbs[b]
        for sc >= 0 && int(sc) < sb.scopes.Len() {
            did := sb.FindDeclInScope(Trunc[u32](sc), atom)
            if did >= 0 {
                // A function expression's own name encloses the function
                // environment. An eval var in that environment shadows it.
                if sb.needs_eval_vars && sb.decls.Items()[int(did)].kind == DeclKind.FunctionName {
                    crossed = true
                }
                return UseRes(body: Trunc[i32](b), decl: did, via: via, crossed_dyn: crossed)
            }
            // A sloppy direct `eval` may add a `var` of this name to the body's
            // variable scope, which shadows the parameter scope outside it and
            // every enclosing body (10.2.11 step 28, 19.2.1.3).
            if sb.scopes.Items()[int(sc)].has_with || (sb.needs_eval_vars && Trunc[u32](sc) == sb.var_scope_id) {
                crossed = true
            }
            sc = sb.scopes.Items()[int(sc)].parent_scope_id
        }
        // A name the body does not declare: the eval's `var` may be it (a use in a
        // parameter default reaches here without passing the variable scope).
        if sb.needs_eval_vars {
            crossed = true
        }
        // FunctionDeclarationInstantiation supplies an implicit arguments
        // binding before any search reaches a declaration in an outer body.
        if sites[b].parent < 0 || (atom == sb.arguments_atom && HasOwnArguments(sb.kind)) {
            return UseRes(body: -1, decl: -1, via: via, crossed_dyn: crossed)
        }
        sc = CreationScope(sbs, sites, b)
        via = Trunc[i32](b)
        b = int(sites[b].parent)
    }
}

// Pass 3: binds each use once and marks the writes, captures and TDZ reads it implies.
// A write inside an inner body counts as a write of the binding.
ResolveUses(a: &Arena, sbs: mut List[BodyScopeBuilder], sites: []CreationSite): OutOfMemory![][]UseRes from a {
    var out := try List[[]UseRes].WithCapacity(a, sbs.Len())
    for bi in 0..sbs.Len() {
        n_uses := sbs.Items()[bi].uses.Len()
        rs := try a.Slice[UseRes](n_uses)
        for ui in 0..n_uses {
            u := sbs.Items()[bi].uses.Items()[ui]
            r := ResolveName(sbs.Items(), sites, bi, u.scope_id, u.name_atom)
            rs[ui] = r
            if r.decl < 0 {
                continue
            }
            seen_unbound := SeesUnboundParam(sbs.Items(), sites, bi, &u, r)
            d := mut sbs.ItemsMut()[int(r.body)].decls.ItemsMut()[int(r.decl)]
            if seen_unbound {
                d.has_tdz = true
            }
            // A `for (let ...)` closure in the loop body captures by value
            // unless the body itself assigns the variable; the head writes the next copy.
            head_write := u.in_for_head && d.is_for_per_iter && int(r.body) == bi && d.scope_id == u.scope_id
            if u.is_write && !head_write {
                d.has_extra_write = true
            }
            if int(r.body) != bi && !r.crossed_dyn {
                d.is_captured = true
            }
        }
        try out.Push(rs[..])
    }
    return out.Done()[..]
}

// 10.2.11 steps 20-21 and 26, 14.15.2 steps 3-4: a formal of a non-simple list and a catch
// parameter are created uninitialized and bound element by element, so use `u` (resolved to `r`)
// can find one in its TDZ only from its own element or an earlier one: in it, or in a closure
// created there. Every other formal needs no hole and no check. A use in a catch parameter's
// element counts as element 0 for the function's formals too, which only costs one a hole.
SeesUnboundParam(sbs: []BodyScopeBuilder, sites: []CreationSite, bi: int, u: &IdentUseSite, r: UseRes): bool {
    db := &sbs[int(r.body)]
    d := &db.decls.Items()[int(r.decl)]
    if d.has_tdz || !BindsInOrder(d.kind, db.OrderedParams()) {
        return false
    }
    var elem := u.param_index
    if int(r.body) != bi {
        // `via` is the closure of the declaring body the use is in; it reads the binding from
        // its creation on.
        if r.via < 0 || sites[int(r.via)].parent != r.body {
            return true
        }
        elem = db.child_creations.Items()[int(sites[int(r.via)].cc)].param_index
    }
    return elem >= 0 && elem <= d.param_index
}

// The capture-by-value dominance rule, once every write is known: a binding
// is copied into closures only if its one write dominates every capturing
// closure's creation site in the declaring body.
MarkCapturesNotByValue(sbs: mut List[BodyScopeBuilder], res: [][]UseRes, sites: []CreationSite) {
    for bi in 0..res.Len() {
        for r in res[bi] {
            if r.decl < 0 || int(r.body) == bi || r.crossed_dyn {
                continue
            }
            db := int(r.body)
            var dominated := false
            if r.via >= 0 && sites[int(r.via)].parent == r.body {
                cc := &sbs.Items()[db].child_creations.Items()[int(sites[int(r.via)].cc)]
                dominated = WriteDominatesCreation(&sbs.Items()[db].decls.Items()[int(r.decl)], cc)
            }
            if !dominated {
                sbs.ItemsMut()[db].decls.ItemsMut()[int(r.decl)].not_by_value = true
            }
        }
    }
}

// Checks statement dominance between `decl`'s write and the `creation`
// of a closure that captures it: true iff the write runs before the creation on every path.
WriteDominatesCreation(decl: &DeclRecordMut, creation: &ChildBodyCreationSite): bool {
    // A named function expression's own name is written once, at entry before any closure exists
    // (Lumen initializes it before it hoists functions), and never again: a write to it throws or
    // does nothing (15.2.5 step 3).
    if decl.kind == DeclKind.FunctionName {
        return true
    }
    // A hoisted function declaration is created at scope entry, before any initializer runs.
    if creation.is_hoisted_fn {
        return false
    }
    // A closure created inside the binding's own initializer (`let x = (() => x)()`).
    if creation.in_init_decl_id >= 0 && Trunc[u32](creation.in_init_decl_id) == decl.decl_id {
        return false
    }
    // Exactly one write: the declaration's initializer, or an unassigned parameter.
    if decl.has_extra_write {
        return false
    }
    if (decl.kind == DeclKind.Var || decl.kind == DeclKind.Let) && !decl.has_init {
        return false
    }
    // A parameter (or catch parameter) is written when its element is bound,
    // before the body and after the closures of its own and earlier elements.
    if decl.kind == DeclKind.Param || decl.kind == DeclKind.CatchParam {
        return creation.param_index < 0 || decl.param_index < creation.param_index
    }
    // Hoisted functions are written at scope entry.
    if decl.is_hoisted_fn {
        return true
    }
    // The statement holding the write precedes the one holding the creation in
    // the declaring scope's own list, with no `case` boundary between them. Both
    // are compared at their outermost step in that scope: a `var` that is a loop
    // body is written again on every iteration of the loop around it.
    if decl.write_scope_id != decl.scope_id {
        return false
    }
    w_step := StepInScope(decl.write_path, decl.scope_id) else { return false }
    c_step := StepInScope(creation.create_path, decl.scope_id) else { return false }
    return c_step.switch_case_id == w_step.switch_case_id && w_step.stmt_ord < c_step.stmt_ord
}

// The outermost step of `path` in scope `scope_id`: the statement of that scope's list it lies in.
StepInScope(path: []StmtStep, scope_id: u32): ?StmtStep {
    for step in path {
        if step.scope_id == scope_id {
            return some(step)
        }
    }
    return none
}

// Pass 4 (`arguments`, `this`, `new.target`, and `super`): an arrow
// takes them from its nearest non-arrow ancestor, and every arrow between them forwards.
ComputeBodyModes(a: &Arena, bodies: []BodyRecord, sbs: mut List[BodyScopeBuilder], atoms: &AtomTable): OutOfMemory![]BodyModes from a {
    n := bodies.Len()
    modes := try a.Slice[BodyModes](n)
    owner_this := try a.Slice[bool](n)
    owner_args := try a.Slice[bool](n)
    for i in 0..n {
        modes[i] = BodyModes(
            args: ArgumentsMode.None,
            this: ThisMode.Global,
            cap_derived_this: false,
            cap_args: false,
            cap_new_target: false,
            cap_super: false,
        )
        owner_this[i] = false
        owner_args[i] = false
    }
    for bi in 0..n {
        if bodies[bi].kind.IsArrow() {
            PropagateArrowCaptures(bodies, modes, owner_this, owner_args, bi)
        }
    }
    arguments_atom := atoms.Lookup("arguments")
    for k in 0..n {
        br := &bodies[k]
        if br.kind.IsArrow() || br.kind == FunctionKind.Script || br.kind == FunctionKind.Module || br.kind == FunctionKind.Eval || br.kind == FunctionKind.ClassFieldInit || br.kind == FunctionKind.StaticBlock {
            continue
        }
        // In a derived constructor `this` is a cell with a hole until `super()` returns.
        modes[k].this = if br.kind == FunctionKind.DerivedConstructor && (owner_this[k] || br.has_direct_eval) {
            ThisMode.DerivedCtorCell
        } else {
            ThisMode.Dynamic
        }
        need_args := br.uses_arguments || br.has_direct_eval || owner_args[k]
        if need_args && arguments_atom != NoAtom && !sbs.Items()[k].DeclaresArguments(arguments_atom) {
            modes[k].args = try sbs.ItemsMut()[k].ArgumentsObjectMode(br)
        }
    }
    return modes[..]
}

// Marks what arrow `bi` takes lexically on itself, on every arrow up to its
// owner, and on the owner (ECMA-262 10.2.1: arrows have no own `this`, `arguments`, `new.target` or `super`).
PropagateArrowCaptures(bodies: []BodyRecord, modes: mut []BodyModes, owner_this: mut []bool, owner_args: mut []bool, bi: int) {
    br := &bodies[bi]
    modes[bi].this = ThisMode.Lexical
    modes[bi].args = ArgumentsMode.Lexical
    need_this := br.uses_this || br.has_direct_eval || br.uses_super_prop || br.uses_super_call
    need_args := br.uses_arguments || br.has_direct_eval
    need_nt := br.uses_new_target || br.uses_super_call || (br.has_direct_eval && br.allow_new_target)
    need_sup := br.uses_super_prop || br.uses_super_call || (br.has_direct_eval && br.allow_super_prop)
    if !(need_this || need_args || need_nt || need_sup) {
        return
    }
    var owner := br.parent_body_id
    for owner >= 0 && bodies[int(owner)].kind.IsArrow() {
        owner = bodies[int(owner)].parent_body_id
    }
    if owner < 0 {
        return
    }
    derived := bodies[int(owner)].allow_super_call
    var cur := Trunc[i32](bi)
    for cur != owner {
        m := mut modes[int(cur)]
        m.cap_derived_this = m.cap_derived_this || (need_this && derived)
        m.cap_args = m.cap_args || need_args
        m.cap_new_target = m.cap_new_target || need_nt
        m.cap_super = m.cap_super || need_sup
        cur = bodies[int(cur)].parent_body_id
    }
    owner_this[int(owner)] = owner_this[int(owner)] || need_this
    owner_args[int(owner)] = owner_args[int(owner)] || need_args
}

// FunctionDeclarationInstantiation step 15-18 (ECMA-262 10.2.11): a parameter or
// a lexically declared function, class or binding named `arguments` shadows the object.
BodyScopeBuilder.DeclaresArguments(&self, arguments_atom: u32): bool {
    // A body declaration in the separate variable scope cannot shadow
    // the arguments object during parameter initialization.
    return self.DeclaresNonVar(0, arguments_atom)
}

BodyScopeBuilder.DeclaresNonVar(&self, scope_id: u32, atom: u32): bool {
    did := self.FindDeclInScope(scope_id, atom)
    return did >= 0 && self.decls.Items()[int(did)].kind != DeclKind.Var
}

// 10.2.11 step 22: a sloppy function with simple parameters gets a mapped
// object, whose parameters are then cells it aliases; every other function an unmapped copy.
BodyScopeBuilder.ArgumentsObjectMode(mut self, br: &BodyRecord): OutOfMemory!ArgumentsMode {
    if br.strict || !br.has_simple_params {
        return ArgumentsMode.Unmapped
    }
    for di in 0..self.decls.Len() {
        if self.decls.Items()[di].kind == DeclKind.Param {
            self.decls.ItemsMut()[di].exposed_to_dyn = true
        }
    }
    return ArgumentsMode.Mapped
}

// Pass 5: assigns storage (`Register`, `CapturedValue`, `Cell`, `ModuleBinding`, `Global`) and slot index to every declaration.
BodyScopeBuilder.AssignStorage(mut self, sloppy_eval: bool) {
    var regs: u32 = 0
    var cells: u32 = 0
    ordered_params := self.OrderedParams()
    for di in 0..self.decls.Len() {
        d := mut self.decls.ItemsMut()[di]
        sc := &self.scopes.Items()[int(d.scope_id)]
        // A binding of a scope an `eval` or `with` body sees is named through its `ScopeDescriptor`.
        d.exposed_to_dyn = d.exposed_to_dyn || sc.needs_static_desc
        // Eval code may name a parameter before its element is bound, unseen by the per-use rule
        // (SeesUnboundParam), which does see every name a `with` body uses.
        if sc.has_direct_eval && BindsInOrder(d.kind, ordered_params) {
            d.has_tdz = true
        }
        // ECMA-262 19.2.1.3. Sloppy eval shares the caller's var bindings.
        // Give them name-based storage like globals. Lumen resolves those
        // names against the caller chain in eval code. A local cell here
        // would shadow the actual variable when an inner eval escapes.
        eval_var := sloppy_eval && d.scope_id == self.var_scope_id && (d.kind == DeclKind.Var || d.kind == DeclKind.Function)
        d.storage = if sc.kind == ScopeKind.Module {
            BindingStorage.ModuleBinding
        } else if sc.kind == ScopeKind.Global || eval_var {
            BindingStorage.Global
        } else if d.exposed_to_dyn || (d.is_captured && d.not_by_value) {
            BindingStorage.Cell
        } else if d.is_captured {
            BindingStorage.CapturedValue
        } else {
            BindingStorage.Register
        }
        match d.storage {
            .Cell {
                d.slot_index = cells
                cells += 1
            }
            .Global { d.slot_index = 0 }
            _ {
                d.slot_index = regs
                regs += 1
            }
        }
    }
    self.register_count = regs
    self.cell_count = cells
}

// Pass 6: each body's resolutions, flat-closure captures, scope records and descriptors.
BuildBodyScopes(
    a: &Arena,
    scratch: &Arena,
    bodies: []BodyRecord,
    sbs: []BodyScopeBuilder,
    res: [][]UseRes,
    modes: []BodyModes,
): OutOfMemory![]BodyScope from a {
    n := sbs.Len()
    var captures := try List[CaptureList].WithCapacity(scratch, n)
    for _ in 0..n {
        try captures.Push(CaptureList(entries: List[CaptureEntry].New(scratch), index: Map[u64, u32].New(scratch)))
    }
    // Every body's resolutions first: a use deep inside adds captures to each body between.
    var all_res := try List[[]NameResolution].WithCapacity(a, n)
    for bi in 0..n {
        try all_res.Push(try BuildResolutions(a, bodies, sbs, mut captures, bi, res[bi]))
    }
    var out := try List[BodyScope].WithCapacity(a, n)
    for bi in 0..n {
        sb := &sbs[bi]
        resolutions := all_res.Items()[bi]
        node_to_res := try a.Slice[i32](bodies[bi].nodes.Len())
        for i in 0..node_to_res.Len() {
            node_to_res[i] = -1
        }
        for ri in 0..resolutions.Len() {
            node_to_res[int(resolutions[ri].node_idx)] = Trunc[i32](ri)
        }
        recs := try BuildScopeRecords(a, sb)
        // A function nested in a `with` or sloppy-`eval` body captures the hidden `dynenv` binding.
        if sb.uses_dynenv && sb.parent_body_id >= 0 && !sb.needs_eval_vars && !bodies[bi].has_with {
            try captures.ItemsMut()[bi].entries.Push(CaptureEntry(
                name_atom: NoAtom,
                target_decl_id: 0xFFFF_FFFF,
                by_value: true,
                src_kind: CaptureSourceKind.ParentRegister,
                src_index: 0,
                is_synthetic: true,
            ))
        }
        m := modes[bi]
        try out.Push(BodyScope(
            body_id: sb.body_id,
            scopes: recs.scopes,
            decls: try BuildBindingDecls(a, sb),
            resolutions: resolutions,
            node_to_res: node_to_res[..],
            captures: try CopyCaptures(a, captures.Items()[bi].entries.Items()),
            descriptors: recs.descriptors,
            opened: try BuildScopeOpenings(a, sb),
            args_mode: m.args,
            this_mode: m.this,
            // Strict eval and an eval in a descendant can both read these
            // cells without introducing any additional variable bindings.
            uses_dynenv: sb.uses_dynenv || sb.has_direct_eval || recs.descriptors.Len() > 0,
            needs_eval_vars: sb.needs_eval_vars,
            captures_derived_this: m.cap_derived_this,
            captures_arguments: m.cap_args,
            captures_new_target: m.cap_new_target,
            captures_super: m.cap_super,
            register_count: sb.register_count,
            cell_count: sb.cell_count,
        ))
    }
    return out.Done()[..]
}

// A body's captures, and each one's index by its declaration: (declaring body, decl id).
view struct CaptureList {
    entries: List[CaptureEntry]
    index: Map[u64, u32]
}

// A body's captures, out of the list a later body's uses may still have added to.
CopyCaptures(a: &Arena, items: []CaptureEntry): OutOfMemory![]CaptureEntry from a {
    out := try a.Slice[CaptureEntry](items.Len())
    for i in 0..items.Len() {
        out[i] = items[i]
    }
    return out[..]
}

IsConstKind(k: DeclKind): bool {
    return k == DeclKind.Const || k == DeclKind.Using || k == DeclKind.AwaitUsing
}

// Builds the `NameResolution` table for every use in body `bi`.
BuildResolutions(
    a: &Arena,
    bodies: []BodyRecord,
    sbs: []BodyScopeBuilder,
    captures: mut List[CaptureList],
    bi: int,
    res: []UseRes,
): OutOfMemory![]NameResolution from a {
    sb := &sbs[bi]
    uses := sb.uses.Items()
    out := try a.Slice[NameResolution](uses.Len())
    for ui in 0..uses.Len() {
        u := uses[ui]
        r := res[ui]
        var kind := ResolutionKind.Global
        var slot: u32 = 0
        var needs_tdz := false
        var is_const := false
        var is_fn_name := false
        var decl_body_id: i32 = -1
        var decl_kind := DeclKind.Var
        is_local := r.decl >= 0 && int(r.body) == bi && !r.crossed_dyn
        if r.crossed_dyn || (r.decl < 0 && sb.uses_dynenv) {
            kind = ResolutionKind.Dynamic
        } else if r.decl >= 0 {
            decl_body_id = r.body
            d := &sbs[int(r.body)].decls.Items()[int(r.decl)]
            decl_kind = d.kind
            needs_tdz = d.has_tdz
            is_const = IsConstKind(d.kind)
            is_fn_name = d.kind == DeclKind.FunctionName
            kind = match d.storage {
                .Register { ResolutionKind.Register }
                .CapturedValue { if is_local { ResolutionKind.Register } else { ResolutionKind.CapturedValue } }
                .Cell { ResolutionKind.Cell }
                .ModuleBinding { ResolutionKind.ModuleBinding }
                .Global { ResolutionKind.Global }
            }
            slot = if is_local || d.storage == BindingStorage.ModuleBinding || d.storage == BindingStorage.Global {
                d.slot_index
            } else {
                try EnsureCaptureChain(bodies, captures, bi, int(r.body), d)
            }
        }
        out[ui] = NameResolution(
            node_idx: u.node_idx,
            name_atom: u.name_atom,
            kind: kind,
            slot_index: slot,
            is_local: is_local,
            needs_tdz: needs_tdz,
            is_const: is_const,
            is_fn_name: is_fn_name,
            decl_body_id: decl_body_id,
            decl_kind: decl_kind,
            is_write: u.is_write,
        )
    }
    return out[..]
}

// Ensures a flat-closure capture chain from the declaring body down to
// `use_body`, returning `use_body`'s capture index (each
// captured slot comes from a parent register, a parent cell, or a parent's own capture).
EnsureCaptureChain(
    bodies: []BodyRecord,
    captures: mut List[CaptureList],
    use_body: int,
    decl_body: int,
    decl: &DeclRecordMut,
): OutOfMemory!u32 {
    key := (u64(Trunc[u32](decl_body)) << 32) | u64(decl.decl_id)
    if ci := captures.Items()[use_body].index.Get(&key) {
        return *ci
    }
    parent_b := int(bodies[use_body].parent_body_id)
    by_val := decl.storage == BindingStorage.CapturedValue
    var src_kind := CaptureSourceKind.ParentCapture
    var src_idx: u32 = 0
    if parent_b == decl_body {
        src_kind = if by_val { CaptureSourceKind.ParentRegister } else { CaptureSourceKind.ParentCell }
        src_idx = decl.slot_index
    } else if parent_b >= 0 {
        src_idx = try EnsureCaptureChain(bodies, captures, parent_b, decl_body, decl)
    }
    cl := mut captures.ItemsMut()[use_body]
    new_ci := Trunc[u32](cl.entries.Len())
    try cl.entries.Push(CaptureEntry(
        name_atom: decl.name_atom,
        target_decl_id: decl.decl_id,
        by_value: by_val,
        src_kind: src_kind,
        src_index: src_idx,
        is_synthetic: false,
    ))
    try cl.index.Set(key, new_ci)
    return new_ci
}

BuildBindingDecls(a: &Arena, sb: &BodyScopeBuilder): OutOfMemory![]BindingDecl from a {
    decls := sb.decls.Items()
    out := try a.Slice[BindingDecl](decls.Len())
    for i in 0..decls.Len() {
        d := &decls[i]
        out[i] = BindingDecl(
            decl_id: d.decl_id,
            scope_id: d.scope_id,
            name_atom: d.name_atom,
            kind: d.kind,
            storage: d.storage,
            slot_index: d.slot_index,
            is_captured: d.is_captured,
            has_tdz: d.has_tdz,
            exposed_to_dyn: d.exposed_to_dyn,
            is_annex_b_hoisted: d.is_annex_b_hoisted,
            annex_b_var_decl_id: d.annex_b_var_decl_id,
            write_count: if d.has_extra_write { 2 } else if d.has_init { 1 } else { 0 },
            has_init: d.has_init,
            decl_pos: d.decl_pos,
        )
    }
    return out[..]
}

// The scopes a node opens, sorted by opener for BodyScope.ScopeOpenedBy: every scope but the
// body's own (its root, and the variable scope of a non-simple list), which come first.
BuildScopeOpenings(a: &Arena, sb: &BodyScopeBuilder): OutOfMemory![]ScopeOpening from a {
    own := int(sb.var_scope_id) + 1
    scopes := sb.scopes.Items()
    out := try a.Slice[ScopeOpening](scopes.Len() - own)
    for i in 0..out.Len() {
        sc := &scopes[own + i]
        out[i] = ScopeOpening(opener: sc.opener, scope_id: sc.scope_id)
    }
    // The walk pushes a scope before the scopes inside it, but the parser numbers a node after
    // the nodes inside it, so the push order is not the key order.
    out.Sort(OpeningLess)
    return out[..]
}

OpeningLess(x: &ScopeOpening, y: &ScopeOpening): bool {
    return x.opener < y.opener
}

// The scope records of a body and the `DynEnv` descriptors its `with` scopes,
// eval variable table and statically named cell scopes need (`DynEnv` descriptors).
BuildScopeRecords(a: &Arena, sb: &BodyScopeBuilder): OutOfMemory!(scopes: []ScopeRecord, descriptors: []ScopeDescriptor) from a {
    var descs := List[ScopeDescriptor].New(a)
    no_entries := try a.Slice[ScopeDescEntry](0)
    if sb.needs_eval_vars {
        try descs.Push(ScopeDescriptor(scope_id: sb.var_scope_id, kind: DynEnvKind.EvalVars, entries: no_entries[..]))
    }
    recs := try a.Slice[ScopeRecord](sb.scopes.Len())
    for si in 0..sb.scopes.Len() {
        sc := &sb.scopes.Items()[si]
        var desc_idx: i32 = -1
        if sc.has_with {
            desc_idx = Trunc[i32](descs.Len())
            try descs.Push(ScopeDescriptor(scope_id: sc.scope_id, kind: DynEnvKind.With, entries: no_entries[..]))
        } else if sc.needs_static_desc {
            entries := try a.Slice[ScopeDescEntry](sc.decl_ids.Len())
            for k in 0..sc.decl_ids.Len() {
                d := &sb.decls.Items()[int(sc.decl_ids.Items()[k])]
                entries[k] = ScopeDescEntry(
                    name_atom: d.name_atom,
                    cell_index: d.slot_index,
                    has_tdz: d.has_tdz,
                    is_const: IsConstKind(d.kind),
                )
            }
            desc_idx = Trunc[i32](descs.Len())
            try descs.Push(ScopeDescriptor(scope_id: sc.scope_id, kind: DynEnvKind.Static, entries: entries[..]))
        }
        recs[si] = ScopeRecord(
            scope_id: sc.scope_id,
            parent_scope_id: sc.parent_scope_id,
            kind: sc.kind,
            has_with: sc.has_with,
            has_direct_eval: sc.has_direct_eval,
            needs_static_desc: sc.needs_static_desc,
            desc_index: desc_idx,
        )
    }
    return (scopes: recs[..], descriptors: descs.Done()[..])
}
