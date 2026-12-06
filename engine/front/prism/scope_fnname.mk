// Why: Resolves a named function expression's own immutable name binding in its root scope when referenced.
// What: `DeclareFunctionNames`.
// How: Injects a `DeclKind.FunctionName` binding into the function's own root scope only when no inner scope shadows it and at least one body references it, keeping unused function names zero-cost.

// Declares the own name of each named function expression that a use in it or below it names (AnalyzeScopes, after
// pass 1 and before resolution). `arguments_atom` is never bound: the function's own `arguments` shadows it
// (10.2.11 step 22).
DeclareFunctionNames(a: &Arena into sbs, sbs: mut List[BodyScopeBuilder], bodies: []BodyRecord, arguments_atom: u32): OutOfMemory!void {
    n := bodies.Len()
    own := try a.Slice[u32](n)
    for i in 0..n {
        own[i] = NoAtom
    }
    var names := Set[u32].New(a)
    var any := false
    for pi in 0..sbs.Len() {
        for cc in sbs.Items()[pi].child_creations.Items() {
            c := int(cc.child_body_id)
            if !cc.is_hoisted_fn && c < n && IsNamedFunctionExpr(&bodies[c], arguments_atom) {
                own[c] = bodies[c].name_atom
                _ = try names.Add(own[c])
                any = true
            }
        }
    }
    if !any {
        return
    }
    used := try a.Slice[bool](n)
    for i in 0..n {
        used[i] = false
    }
    for d in 0..sbs.Len() {
        for u in sbs.Items()[d].uses.Items() {
            if names.Has(&u.name_atom) {
                MarkNearestOwner(bodies, own[..], used, d, u.name_atom)
            }
        }
    }
    for c in 0..n {
        if used[c] {
            try sbs.ItemsMut()[c].DeclareFunctionName(a, own[c], bodies[c].start_pos)
        }
    }
}

// Whether `br` is a named function expression's body that can bind its own name: a function, generator or async
// function (not an arrow, a method or a class body) with a name other than `arguments`. Its creation site is not a
// hoisted declaration (the caller checks).
IsNamedFunctionExpr(br: &BodyRecord, arguments_atom: u32): bool {
    if br.name_atom == NoAtom || br.name_atom == arguments_atom {
        return false
    }
    return match br.kind {
        .Function | .Generator | .AsyncFunction | .AsyncGenerator { true }
        _ { false }
    }
}

// Marks the innermost body, from `d` outward, whose own name is `atom`: the one a use of `atom` in `d` can reach.
MarkNearestOwner(bodies: []BodyRecord, own: []u32, used: mut []bool, d: int, atom: u32) {
    var b := d
    for b >= 0 && b < bodies.Len() {
        if own[b] == atom {
            used[b] = true
            return
        }
        b = int(bodies[b].parent_body_id)
    }
}

// Declares `atom` as the body's own name in its root scope, unless one of its own scopes that funcEnv encloses (the
// root, the variable and the top lexical scope) declares it already.
BodyScopeBuilder.DeclareFunctionName(mut self, a: &Arena into self, atom: u32, pos: u32): OutOfMemory!void {
    if self.FindDeclInScope(0, atom) >= 0 || self.FindDeclInScope(self.var_scope_id, atom) >= 0 || self.FindDeclInScope(self.lex_root_scope_id, atom) >= 0 {
        return
    }
    no_path := try a.Slice[StmtStep](0)
    _ = try self.AddDecl(a, 0, atom, DeclKind.FunctionName, true, false, false, pos, 0, no_path[..])
}
