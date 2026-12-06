// Why: Verifies Annex B.3 sloppy-mode function declaration hoisting and catch/for-head scoping rules in scope analysis.
// What: `AnnexBHoisted` and unit tests covering Annex B.3.1 through B.3.5.
// How: Parses sloppy script fixtures and asserts `is_annex_b_hoisted` and declaration scopes directly on `BodyScope`.

// Whether the block-level function `name` of body `bi` of `src` (a sloppy script) gets Annex B's
// var binding; none when `src` does not parse or declares no block function of that name.
AnnexBHoisted(a: &Arena, src: str, bi: int, name: str): ?bool {
    u := ParseOk(a, src, false) else {
        return none
    }
    atom := u.atoms.Lookup(name)
    for d in u.scopes[bi].decls {
        if d.name_atom == atom && d.kind == DeclKind.Function && d.scope_id != 0 {
            return some(d.is_annex_b_hoisted)
        }
    }
    return none
}

test "annex B.3.2: block-level function declarations get a var binding unless `var F` would be an error" (sys: &System) {
    a := sys.arena
    // A plain function in a sloppy block, in a function and at the script's top level.
    Assert(AnnexBHoisted(a, "function g() { { function f() {} } }", 1, "f").Must())
    Assert(AnnexBHoisted(a, "{ function f() {} }", 0, "f").Must())
    // A function of an enclosing block is lexical there: `var f` in the inner block would clash.
    Assert(AnnexBHoisted(a, "function g() { { function f() { return 1 } { function f() { return 2 } } } }", 1, "f").Must())
    u := ParseOk(a, "function g() { { function f() { return 1 } { function f() { return 2 } } } }", false).Must()
    var hoisted := 0
    for d in u.scopes[1].decls {
        if d.name_atom == u.atoms.Lookup("f") && d.is_annex_b_hoisted {
            hoisted += 1
        }
    }
    Assert(hoisted == 1)
    // A sloppy block may repeat the function (B.3.2.4); the repeat merges into one hoisted binding.
    Assert(AnnexBHoisted(a, "function g() { { function f() {} function f() {} } }", 1, "f").Must())
    // `arguments` is in parameterNames where the function makes its arguments object (10.2.11 step 22.f).
    Assert(!AnnexBHoisted(a, "function g() { { function arguments() {} } }", 1, "arguments").Must())
    Assert(!AnnexBHoisted(a, "function g(..._) { { function arguments() {} } }", 1, "arguments").Must())
    // At the script's top level `arguments` is an ordinary name.
    Assert(AnnexBHoisted(a, "{ function arguments() {} }", 0, "arguments").Must())
    // Strict code, generators and async functions get no var binding.
    Assert(!AnnexBHoisted(a, "'use strict'; { function f() {} }", 0, "f").Must())
    Assert(!AnnexBHoisted(a, "{ function* f() {} }", 0, "f").Must())
}

test "annex B.3.3: a function declaration as an `if` clause is in a block of its own and hoisted" (sys: &System) {
    a := sys.arena
    Assert(AnnexBHoisted(a, "function g() { if (true) function f() {} }", 1, "f").Must())
    Assert(AnnexBHoisted(a, "function g() { if (false) ; else function f() {} }", 1, "f").Must())
    // Strict code refuses the form outright.
    Assert(ParseOk(a, "'use strict'; if (true) function f() {}", false).IsNone())
}

test "annex B.3.1: a labelled function declaration is declared like an unlabelled one" (sys: &System) {
    a := sys.arena
    u := ParseOk(a, "function g() { l: function k() {} return k }", false).Must()
    d := FindDeclByName(&u, 1, "k").Must()
    Assert(d.kind == DeclKind.Function)
    Assert(d.scope_id == 0)
    // In a block it is a block-level function, hoisted as one.
    Assert(AnnexBHoisted(a, "function g() { { l: function k() {} } }", 1, "k").IsSome())
    // Never the body of an `if`, a loop or a `with` (IsLabelledFunction).
    Assert(ParseOk(a, "if (1) l: function k() {}", false).IsNone())
    Assert(ParseOk(a, "while (0) l: function k() {}", false).IsNone())
}

test "annex B.3.4: `var` and block functions over a catch parameter that is one name" (sys: &System) {
    a := sys.arena
    // `var e` in the catch block: allowed, and it names the function's var.
    u := ParseOk(a, "function g() { try {} catch (e) { var e = 1 } return e }", false).Must()
    d := FindDeclByName(&u, 1, "e").Must()
    Assert(d.kind == DeclKind.CatchParam || d.kind == DeclKind.Var)
    // A block function over a one-name catch parameter is hoisted; over a pattern it is not.
    Assert(AnnexBHoisted(a, "function g() { try {} catch (f) { { function f() {} } } }", 1, "f").Must())
    Assert(!AnnexBHoisted(a, "function g() { try {} catch ({ f }) { { function f() {} } } }", 1, "f").Must())
    // A pattern parameter forbids `var` of its names, and `for-of`'s var is no exception.
    Assert(ParseOk(a, "try {} catch ({ e }) { var e }", false).IsNone())
    Assert(ParseOk(a, "try {} catch (e) { for (var e of []) ; }", false).IsSome())
}

test "annex B.3.5: an initializer in a sloppy `for (var x = i in o)` head" (sys: &System) {
    a := sys.arena
    u := ParseOk(a, "function g() { for (var x = 1 in {}) ; return x }", false).Must()
    d := FindDeclByName(&u, 1, "x").Must()
    Assert(d.kind == DeclKind.Var)
    Assert(d.scope_id == 0)
    // Strict code, `let`, a pattern and `for-of` refuse it.
    Assert(ParseOk(a, "'use strict'; for (var x = 1 in {}) ;", false).IsNone())
    Assert(ParseOk(a, "for (let x = 1 in {}) ;", false).IsNone())
    Assert(ParseOk(a, "for (var [x] = 1 in {}) ;", false).IsNone())
    Assert(ParseOk(a, "for (var x = 1 of []) ;", false).IsNone())
}
