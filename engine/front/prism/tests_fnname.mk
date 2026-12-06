// Why: Tests scope resolution and capture behavior for a named function expression's own immutable name binding.
// What: `FnNameDecl` and unit tests for used/unused names, shadowing, sloppy writes, and inner captures.
// How: Inspects `DeclKind.FunctionName` and `NameResolution` records produced by `ParseOk`.

// The FunctionName declaration of `name` in body `bi` of script `src`, if any.
FnNameDecl(a: &Arena, src: str, bi: int, name: str): ?BindingDecl {
    u := ParseOk(a, src, false) else {
        return none
    }
    atom := u.atoms.Lookup(name)
    for d in u.scopes[bi].decls {
        if d.name_atom == atom && d.kind == DeclKind.FunctionName {
            return some(d)
        }
    }
    return none
}

test "a named function expression's own name is an immutable, TDZ-free binding of its body when used (15.2.5)" (sys: &System) {
    a := sys.arena
    u := ParseOk(a, "var f = function g(n) { return n ? g(n - 1) : 0; };", false).Must()
    d := FindDeclByName(&u, 1, "g").Must()
    Assert(d.kind == DeclKind.FunctionName && !d.has_tdz && d.scope_id == 0)
    r := FindResByName(&u, 1, "g").Must()
    Assert(r.is_local && r.is_fn_name && !r.is_const && !r.needs_tdz)
    // The script does not see it.
    Assert(FindDeclByName(&u, 0, "g").IsNone())
    // An unused name costs nothing: no binding.
    Assert(FindDeclByName(&ParseOk(a, "var f = function g(n) { return n; };", false).Must(), 1, "g").IsNone())
}

test "a function's own scopes shadow its own name: a parameter, var, function or let of that name binds none" (sys: &System) {
    a := sys.arena
    for src in [
        "var f = function g(g) { return g; };",
        "var f = function g() { var g = 1; return g; };",
        "var f = function g() { function g() {} return g; };",
        "var f = function g() { let g = 1; return g; };",
        "var f = function g(a = 1) { var g; return g; };",
    ] {
        u := ParseOk(a, src, false).Must()
        Assert(FindDeclByName(&u, 1, "g").Must().kind != DeclKind.FunctionName)
    }
    // A name `arguments` is the function's arguments object; declarations and arrows bind no own name.
    Assert(FnNameDecl(a, "var f = function arguments() { return arguments; };", 1, "arguments").IsNone())
    Assert(FnNameDecl(a, "function g() { return g; }", 1, "g").IsNone())
    // An inner block's declaration shadows it only there.
    Assert(FnNameDecl(a, "var f = function g() { { let g = 1; } return g; };", 1, "g").IsSome())
}

test "a nested function reaches its enclosing function expression's own name through a capture" (sys: &System) {
    a := sys.arena
    u := ParseOk(a, "var f = function g() { return () => g; };", false).Must()
    Assert(FindDeclByName(&u, 1, "g").Must().kind == DeclKind.FunctionName)
    r := FindResByName(&u, 2, "g").Must()
    // Captured by value: its single write precedes every closure.
    Assert(!r.is_local && r.is_fn_name && r.kind == ResolutionKind.CapturedValue)
    // The innermost function expression of the name binds it; the outer one, unused, binds none.
    v := ParseOk(a, "var f = function g() { return function g() { return g; }; };", false).Must()
    Assert(FindDeclByName(&v, 1, "g").IsNone())
    Assert(FindDeclByName(&v, 2, "g").Must().kind == DeclKind.FunctionName)
}
