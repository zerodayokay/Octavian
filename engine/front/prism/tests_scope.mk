// Why: Tests scope analysis, binding storage classification, capture-by-value dominance, `arguments`/`this` modes, `ScopeDescriptor`s, and `shared struct` bindings.
// What: Scope inspection helpers (`FindDeclByName`, `FindResByName`, `HasDescriptorKind`, `TdzOf`) and 18 scope-analysis unit tests.
// How: Asserts exact `BindingStorage`, `NameResolution`, `CaptureEntry`, TDZ flags, and `ScopeDescriptor` entries across functions, arrows, loops, classes, modules, `eval`, and `with`.

FindDeclByName(u: &ParseUnit, body_idx: int, name: str): ?BindingDecl {
    atom := u.atoms.Lookup(name)
    if atom == NoAtom {
        return none
    }
    for d in u.scopes[body_idx].decls {
        if d.name_atom == atom {
            return some(d)
        }
    }
    return none
}

FindResByName(u: &ParseUnit, body_idx: int, name: str): ?NameResolution {
    atom := u.atoms.Lookup(name)
    if atom == NoAtom {
        return none
    }
    for r in u.scopes[body_idx].resolutions {
        if r.name_atom == atom {
            return some(r)
        }
    }
    return none
}

HasDescriptorKind(bs: &BodyScope, kind: DynEnvKind): bool {
    for desc in bs.descriptors {
        if desc.kind == kind {
            return true
        }
    }
    return false
}

StaticDescHasName(u: &ParseUnit, bs: &BodyScope, name: str): bool {
    atom := u.atoms.Lookup(name)
    if atom == NoAtom {
        return false
    }
    for desc in bs.descriptors {
        if desc.kind == DynEnvKind.Static {
            for ent in desc.entries {
                if ent.name_atom == atom {
                    return true
                }
            }
        }
    }
    return false
}

// Whether `name`, declared in body `bi` of the script `src`, has a TDZ; none when `src` does not
// parse or does not declare it.
TdzOf(a: &Arena, src: str, bi: int, name: str): ?bool {
    u := ParseOk(a, src, false) else {
        return none
    }
    d := FindDeclByName(&u, bi, name) else {
        return none
    }
    return some(d.has_tdz)
}

// `name` (as TdzOf) is declared and has a TDZ.
HasTdz(a: &Arena, src: str, bi: int, name: str): bool {
    t := TdzOf(a, src, bi, name) else {
        return false
    }
    return t
}

// `name` (as TdzOf) is declared and has no TDZ.
NoTdz(a: &Arena, src: str, bi: int, name: str): bool {
    t := TdzOf(a, src, bi, name) else {
        return false
    }
    return !t
}

test "a parameter has a TDZ only where its own or an earlier element can read it (10.2.11, 14.15.2)" (sys: &System) {
    a := sys.arena
    // Read by its own or an earlier element, in it or in a closure made there: 10.2.11 step 26
    // binds the elements in order, so the read can find it unbound.
    Assert(HasTdz(a, "function f(a = b, b) {}", 1, "b") && NoTdz(a, "function f(a = b, b) {}", 1, "a"))
    Assert(HasTdz(a, "function f(a = a) {}", 1, "a"))
    Assert(HasTdz(a, "function f(a = (b = 1), b) {}", 1, "b"))
    Assert(HasTdz(a, "function f(a = () => b, b) {}", 1, "b"))
    Assert(HasTdz(a, "function f({x = y, y}) {}", 1, "y"))
    // Read only by later elements or the body, which run once it is bound: no TDZ.
    Assert(NoTdz(a, "function f(a, b = a) { return () => a + b }", 1, "a"))
    Assert(NoTdz(a, "function f(a, b = () => a) { return b }", 1, "a"))
    Assert(NoTdz(a, "function f({x}, ...y) { return x + y }", 1, "x") && NoTdz(a, "function f({x}, ...y) { return x + y }", 1, "y"))
    Assert(NoTdz(a, "function f(a = 1) { a = 2; return () => a }", 1, "a"))
    Assert(NoTdz(a, "function f(a, b) { return a + b }", 1, "a"))
    // Eval code may name any formal while it is unbound; a `with` body's names are seen like any
    // other use, so only one made in an element counts.
    Assert(HasTdz(a, "function f(a = 1) { eval('') }", 1, "a"))
    // Also a formal declared after the eval site, in an element before its own, or reached from
    // eval in a closure an element makes (ExposeEnclosingScopes), and a catch parameter's names.
    Assert(HasTdz(a, "function f(a = eval('b'), b) {}", 1, "b"))
    Assert(HasTdz(a, "function f(a = () => eval('b'), b) {}", 1, "b"))
    Assert(HasTdz(a, "try {} catch ({a = eval('b'), b}) {}", 0, "b"))
    // A simple list binds every formal before any code runs: eval sees none unbound.
    Assert(NoTdz(a, "function f(a) { eval('a') }", 1, "a"))
    Assert(NoTdz(a, "function f(a = 1) { with (a) { a } }", 1, "a"))
    Assert(HasTdz(a, "function f(a = () => { with (o) { b } }, b) {}", 1, "b"))
    // A catch parameter's names are bound in order too (14.15.2 steps 3-4).
    Assert(HasTdz(a, "try {} catch ({a = b, b}) {}", 0, "b") && NoTdz(a, "try {} catch ({a = b, b}) {}", 0, "a"))
    Assert(NoTdz(a, "try {} catch (e) { e }", 0, "e"))
    // The use in the default carries the check.
    u := ParseOk(a, "function f(a = b, b) {}", false).Must()
    Assert(FindResByName(&u, 1, "b").Must().needs_tdz)
}

// The scope kind a node opens around itself, or none.
OwnScopeKind(k: NodeKind): ?ScopeKind {
    return match k {
        .Block | .ForStmt | .ForInStmt | .ForOfStmt | .SwitchStmt { some(ScopeKind.Block) }
        .CatchClause { some(ScopeKind.Catch) }
        .ClassDecl | .ClassExpr { some(ScopeKind.Class) }
        _ { none }
    }
}

test "each scope a node opens is found by its opener key, in any walk order" (sys: &System) {
    a := sys.arena
    src := "function f(o) { { let a } for (let i of o) {} for (let j = 0; j < 1; j++) {} for (const k in o) {} switch (o) { case 1: let c } try {} catch (e) {} if (o) { let d } else ; with (o) {} class C {} (class D {}) }"
    u := ParseOk(a, src, false).Must()
    bs := &u.scopes[1]
    br := &u.bodies[1]
    var own_count := 0
    var arm_count := 0
    for i in 0..br.nodes.Len() {
        n := br.nodes[i]
        own := bs.ScopeOpenedBy(ScopeOpener(Trunc[u32](i), false))
        Assert(own.IsSome() == OwnScopeKind(n.kind).IsSome())
        if sid := own {
            Assert(bs.scopes[int(sid)].kind == OwnScopeKind(n.kind).Must())
            own_count += 1
        }
        // An `if` arm and a `with` body get a scope around themselves (B.3.4), keyed apart from
        // the scope a Block arm opens inside it.
        var arms: [2]u32 = [0, 0]
        var want := ScopeKind.Block
        if n.kind == NodeKind.IfStmt {
            arms = [br.extra[int(n.b)], br.extra[int(n.b) + 1]]
        } else if n.kind == NodeKind.WithStmt {
            arms = [n.b, 0]
            want = ScopeKind.With
        }
        for s in arms {
            if s == 0 {
                continue
            }
            arm := bs.ScopeOpenedBy(ScopeOpener(s, true)).Must()
            Assert(bs.scopes[int(arm)].kind == want && bs.scopes[int(arm)].parent_scope_id == 0)
            if inner := bs.ScopeOpenedBy(ScopeOpener(s, false)) {
                Assert(inner != arm && bs.scopes[int(inner)].parent_scope_id == Trunc[i32](arm))
            }
            arm_count += 1
        }
    }
    // Every scope but the body's root is opened by a node: fifteen by their own node (the three
    // loop bodies, the try and catch blocks among them), and three by arm keys (two `if` arms
    // and the `with` body).
    Assert(own_count == 15 && arm_count == 3 && own_count + arm_count == bs.scopes.Len() - 1)
    Assert(bs.opened.Len() == bs.scopes.Len() - 1)
    Assert(bs.ScopeOpenedBy(NoOpener).IsNone())
}

test "scope analysis: all resolution kinds (Register, CapturedValue, Cell, ModuleBinding, Global, Dynamic)" (sys: &System) {
    a := sys.arena

    // Script: local Register, CapturedValue (const/dominant let), Cell (mutated closure), Global, Dynamic (with)
    src := "function f(p) { let reg = 1; const capVal = 2; let cellVar = 3; const fn1 = () => capVal + cellVar + globalSym; cellVar = 4; with (obj) { return dynSym + reg; } }"
    u := ParseOk(a, src, false).Must()
    Assert(u.scopes.Len() == 3)

    // `reg` in body 1: Register (note: `with (obj)` only marks enclosing/with scopes, `reg` is not in with? Wait: inside `f`, `with` is a child scope of Function scope so `f`'s Function scope IS exposed to `with` -> let's check both a `with`-free function and a `with` function!)
    // Use separate clean function for pure Register/CapturedValue/Cell/Global:
    u_clean := ParseOk(a, "function f(p) { let reg = 1; const capVal = 2; let cellVar = 3; const fn1 = () => capVal + cellVar + globalSym; cellVar = 4; return reg + p; }", false).Must()
    Assert(FindDeclByName(&u_clean, 1, "reg").Must().storage == BindingStorage.Register)
    Assert(FindDeclByName(&u_clean, 1, "p").Must().storage == BindingStorage.Register)
    Assert(FindDeclByName(&u_clean, 1, "capVal").Must().storage == BindingStorage.CapturedValue)
    Assert(FindDeclByName(&u_clean, 1, "cellVar").Must().storage == BindingStorage.Cell)

    // Check inner arrow resolutions in body 2:
    Assert(FindResByName(&u_clean, 2, "capVal").Must().kind == ResolutionKind.CapturedValue)
    Assert(FindResByName(&u_clean, 2, "cellVar").Must().kind == ResolutionKind.Cell)
    Assert(FindResByName(&u_clean, 2, "globalSym").Must().kind == ResolutionKind.Global)
    Assert(FindResByName(&u_clean, 1, "reg").Must().kind == ResolutionKind.Register)

    // Check ModuleBinding in Module goal:
    u_mod := ParseOk(a, "import { imp } from 'm'; export const mb = 10; const fn = () => imp + mb;", true).Must()
    Assert(FindDeclByName(&u_mod, 0, "imp").Must().storage == BindingStorage.ModuleBinding)
    Assert(FindDeclByName(&u_mod, 0, "mb").Must().storage == BindingStorage.ModuleBinding)
    Assert(FindResByName(&u_mod, 1, "imp").Must().kind == ResolutionKind.ModuleBinding)
    Assert(FindResByName(&u_mod, 1, "mb").Must().kind == ResolutionKind.ModuleBinding)

    // Child function/arrow parameters and locals inside a Module must be Register/CapturedValue/Cell,
    // NEVER ModuleBinding (only body 0's ScopeKind.Module bindings are ModuleBinding).
    u_mod_fn := ParseOk(a, "export const top = 1; export function add(a, b) { const c = a + b; return c + top; } export const arr = (x, y) => x * y;", true).Must()
    Assert(FindDeclByName(&u_mod_fn, 0, "top").Must().storage == BindingStorage.ModuleBinding)
    Assert(FindDeclByName(&u_mod_fn, 0, "add").Must().storage == BindingStorage.ModuleBinding)
    Assert(FindDeclByName(&u_mod_fn, 1, "a").Must().storage == BindingStorage.Register)
    Assert(FindDeclByName(&u_mod_fn, 1, "b").Must().storage == BindingStorage.Register)
    Assert(FindDeclByName(&u_mod_fn, 1, "c").Must().storage == BindingStorage.Register)
    Assert(FindResByName(&u_mod_fn, 1, "a").Must().kind == ResolutionKind.Register)
    Assert(FindResByName(&u_mod_fn, 1, "b").Must().kind == ResolutionKind.Register)
    Assert(FindResByName(&u_mod_fn, 1, "c").Must().kind == ResolutionKind.Register)
    Assert(FindResByName(&u_mod_fn, 1, "top").Must().kind == ResolutionKind.ModuleBinding)
    Assert(FindDeclByName(&u_mod_fn, 2, "x").Must().storage == BindingStorage.Register)
    Assert(FindDeclByName(&u_mod_fn, 2, "y").Must().storage == BindingStorage.Register)
    Assert(FindResByName(&u_mod_fn, 2, "x").Must().kind == ResolutionKind.Register)
    Assert(FindResByName(&u_mod_fn, 2, "y").Must().kind == ResolutionKind.Register)

    // Check Dynamic resolution inside `with`:
    Assert(FindResByName(&u, 1, "dynSym").Must().kind == ResolutionKind.Dynamic)
}

test "scope analysis: F9 capture-by-value dominance positive and negative counterexamples" (sys: &System) {
    a := sys.arena

    // 1. Positive: initialized before closure creation, never reassigned -> CapturedValue
    u_pos := ParseOk(a, "function f() { let x = 10; const g = () => x; return g(); }", false).Must()
    Assert(FindDeclByName(&u_pos, 1, "x").Must().storage == BindingStorage.CapturedValue)
    Assert(FindResByName(&u_pos, 2, "x").Must().kind == ResolutionKind.CapturedValue)
    Assert(u_pos.scopes[2].captures.Len() == 1)
    Assert(u_pos.scopes[2].captures[0].by_value)
    Assert(u_pos.scopes[2].captures[0].src_kind == CaptureSourceKind.ParentRegister)

    // 2. Negative: subsequent write after closure creation -> Cell
    u_sub := ParseOk(a, "function f() { let x = 10; const g = () => x; x = 20; return g(); }", false).Must()
    Assert(FindDeclByName(&u_sub, 1, "x").Must().storage == BindingStorage.Cell)
    Assert(!u_sub.scopes[2].captures[0].by_value)
    Assert(u_sub.scopes[2].captures[0].src_kind == CaptureSourceKind.ParentCell)

    // 3. Negative: inner closure writes captured variable -> Cell
    u_wr := ParseOk(a, "function f() { let x = 10; const g = () => { x = 2; }; return g; }", false).Must()
    Assert(FindDeclByName(&u_wr, 1, "x").Must().storage == BindingStorage.Cell)

    // 4. Negative: closure created inside binding's own initializer -> Cell (TDZ/self-reference risk)
    u_init := ParseOk(a, "function f() { let g = () => g; return g; }", false).Must()
    Assert(FindDeclByName(&u_init, 1, "g").Must().storage == BindingStorage.Cell)

    // 5. Negative: hoisted FunctionDeclaration created before let initializer -> Cell
    u_hoist := ParseOk(a, "function f() { const r = g(); let x = 5; function g() { return x; } return r; }", false).Must()
    Assert(FindDeclByName(&u_hoist, 1, "x").Must().storage == BindingStorage.Cell)

    // 6. Negative: switch fallthrough -> Cell
    u_sw := ParseOk(a, "function f(k) { switch (k) { case 1: const g = () => x; case 2: var x = 9; } }", false).Must()
    Assert(FindDeclByName(&u_sw, 1, "x").Must().storage == BindingStorage.Cell)

    // 7. `for (let i ...)`: each iteration's copy is the write; a body closure captures by
    //    value unless the body assigns the variable. The update clause writes the next copy.
    u_for := ParseOk(a, "function f() { const arr = []; for (let i = 0; i < 3; i++) { arr.push(() => i); } return arr; }", false).Must()
    Assert(FindDeclByName(&u_for, 1, "i").Must().storage == BindingStorage.CapturedValue)
    u_for_w := ParseOk(a, "function f() { const arr = []; for (let i = 0; i < 3; i++) { arr.push(() => i); i += 1; } return arr; }", false).Must()
    Assert(FindDeclByName(&u_for_w, 1, "i").Must().storage == BindingStorage.Cell)
    // A closure in the head is created where the update may write after it: a cell.
    u_for_h := ParseOk(a, "function f(fs) { for (let i = 0; i < 3; fs.push(() => i), i++) {} }", false).Must()
    Assert(FindDeclByName(&u_for_h, 1, "i").Must().storage == BindingStorage.Cell)
    // A closure that writes the variable makes it a cell even when the body does not.
    u_for_c := ParseOk(a, "function f(fs) { for (let i = 0; i < 3; i++) { fs.push(() => { i = 9; }); } }", false).Must()
    Assert(FindDeclByName(&u_for_c, 1, "i").Must().storage == BindingStorage.Cell)

    // 8. `for (const x of items)` gets one binding per iteration (CapturedValue if body never writes x, Cell if written)
    u_forof := ParseOk(a, "function f(items) { const arr = []; for (const x of items) { arr.push(() => x); } return arr; }", false).Must()
    Assert(FindDeclByName(&u_forof, 1, "x").Must().storage == BindingStorage.CapturedValue)
    u_forlet := ParseOk(a, "function f(items) { const arr = []; for (let x of items) { arr.push(() => { x = 1; }); } return arr; }", false).Must()
    Assert(FindDeclByName(&u_forlet, 1, "x").Must().storage == BindingStorage.Cell)

    // 10. The declaration must precede the closure's creation in the statement list.
    u_after := ParseOk(a, "function f() { const g = () => x; let x = 1; return g; }", false).Must()
    Assert(FindDeclByName(&u_after, 1, "x").Must().storage == BindingStorage.Cell)
    // ... or an enclosing one: a closure in a nested block after the declaration is by value,
    // a declaration in a nested block that the closure's statement does not follow is not.
    u_nest := ParseOk(a, "function f(c) { const x = 1; if (c) { return () => x; } }", false).Must()
    Assert(FindDeclByName(&u_nest, 1, "x").Must().storage == BindingStorage.CapturedValue)
    u_var := ParseOk(a, "function f(c) { if (c) { var x = 1; } return () => x; }", false).Must()
    Assert(FindDeclByName(&u_var, 1, "x").Must().storage == BindingStorage.Cell)
    // A parameter never assigned is written at entry: by value.
    u_par := ParseOk(a, "function f(p) { return () => p; }", false).Must()
    Assert(FindDeclByName(&u_par, 1, "p").Must().storage == BindingStorage.CapturedValue)

    // 9. Multi-level transitive flat closure capture forwarding (`ParentRegister` -> `ParentCapture`)
    u_flat := ParseOk(a, "function outer() { const v = 7; return () => () => v; }", false).Must()
    Assert(FindDeclByName(&u_flat, 1, "v").Must().storage == BindingStorage.CapturedValue)
    Assert(u_flat.scopes[2].captures.Len() == 1)
    Assert(u_flat.scopes[2].captures[0].src_kind == CaptureSourceKind.ParentRegister)
    Assert(u_flat.scopes[3].captures.Len() == 1)
    Assert(u_flat.scopes[3].captures[0].src_kind == CaptureSourceKind.ParentCapture)
}

test "scope analysis: Annex B.3.3 block-level function hoisting (unblocked vs blocked)" (sys: &System) {
    a := sys.arena

    // Unblocked sloppy block FunctionDeclaration hoists `is_annex_b_hoisted` to var scope!
    u_ok := ParseOk(a, "function f() { { function inner() { return 1; } } return inner(); }", false).Must()
    var saw_hoisted := false
    for d in u_ok.scopes[1].decls {
        if d.name_atom == u_ok.atoms.Lookup("inner") && d.is_annex_b_hoisted {
            saw_hoisted = true
        }
    }
    Assert(saw_hoisted)

    // Blocked by intermediate lexical `let inner`: must NOT hoist via Annex B.3.3!
    u_blk := ParseOk(a, "function f() { let inner = 1; { function inner() { return 2; } } return inner; }", false).Must()
    for d in u_blk.scopes[1].decls {
        if d.name_atom == u_blk.atoms.Lookup("inner") {
            Assert(!d.is_annex_b_hoisted)
        }
    }

    // Blocked by parameter `inner`: must NOT hoist!
    u_pblk := ParseOk(a, "function f(inner) { { function inner() { return 2; } } return inner; }", false).Must()
    for d in u_pblk.scopes[1].decls {
        if d.name_atom == u_pblk.atoms.Lookup("inner") {
            Assert(!d.is_annex_b_hoisted)
        }
    }
}

test "scope analysis: arguments modes (None, Mapped, Unmapped, Lexical) and this modes (Global, Dynamic, DerivedCtorCell, Lexical)" (sys: &System) {
    a := sys.arena

    // ArgumentsMode.None
    u_none := ParseOk(a, "function f(a) { return a; }", false).Must()
    Assert(u_none.scopes[1].args_mode == ArgumentsMode.None)
    Assert(u_none.scopes[1].this_mode == ThisMode.Dynamic)
    Assert(u_none.scopes[0].this_mode == ThisMode.Global)

    // ArgumentsMode.Mapped forces simple parameters to `Cell`
    u_map := ParseOk(a, "function f(a, b) { return arguments[0] + b; }", false).Must()
    Assert(u_map.scopes[1].args_mode == ArgumentsMode.Mapped)
    Assert(FindDeclByName(&u_map, 1, "a").Must().storage == BindingStorage.Cell)
    Assert(FindDeclByName(&u_map, 1, "b").Must().storage == BindingStorage.Cell)

    // ArgumentsMode.Unmapped in strict mode OR non-simple params (params remain Register unless captured)
    u_strict := ParseOk(a, "\"use strict\"; function f(a) { return arguments[0] + a; }", false).Must()
    Assert(u_strict.scopes[1].args_mode == ArgumentsMode.Unmapped)
    Assert(FindDeclByName(&u_strict, 1, "a").Must().storage == BindingStorage.Register)

    u_nonsimple := ParseOk(a, "function f(a = 1) { return arguments[0]; }", false).Must()
    Assert(u_nonsimple.scopes[1].args_mode == ArgumentsMode.Unmapped)

    // ArgumentsMode.Lexical in arrow inherits from enclosing function
    u_arrow_args := ParseOk(a, "function f(a) { return () => arguments[0]; }", false).Must()
    Assert(u_arrow_args.scopes[1].args_mode == ArgumentsMode.Mapped)
    Assert(u_arrow_args.scopes[2].args_mode == ArgumentsMode.Lexical)
    Assert(u_arrow_args.scopes[2].captures_arguments)

    // ThisMode.DerivedCtorCell + Lexical capture by inner arrow
    u_ctor := ParseOk(a, "class B {} class D extends B { constructor() { const g = () => this; super(); } }", false).Must()
    // bodies: 0=Script, 1=D.ctor, 2=arrow inside D.ctor
    Assert(u_ctor.scopes[1].this_mode == ThisMode.DerivedCtorCell)
    Assert(u_ctor.scopes[2].this_mode == ThisMode.Lexical)
    Assert(u_ctor.scopes[2].captures_derived_this)
}

test "scope analysis: with and sloppy/strict direct eval ScopeDescriptors (L1-38)" (sys: &System) {
    a := sys.arena

    // 1. `with (obj)` emits DynEnvKind.With descriptor + Static descriptor on enclosing scope,
    //    deopts outer binding lookups inside `with` to Dynamic and marks outer bindings as Cell!
    u_with := ParseOk(a, "function f(obj) { let x = 1; let y = 2; with (obj) { let inner = x + z; return inner; } return y; }", false).Must()
    bs_with := &u_with.scopes[1]
    Assert(bs_with.uses_dynenv)
    Assert(!bs_with.needs_eval_vars)
    Assert(HasDescriptorKind(bs_with, DynEnvKind.With))
    Assert(HasDescriptorKind(bs_with, DynEnvKind.Static))
    Assert(StaticDescHasName(&u_with, bs_with, "x"))
    Assert(StaticDescHasName(&u_with, bs_with, "y"))
    Assert(FindDeclByName(&u_with, 1, "x").Must().storage == BindingStorage.Cell)
    Assert(FindDeclByName(&u_with, 1, "y").Must().storage == BindingStorage.Cell)
    // Proven local `inner` inside `with` block stays Register; outer `x` and unknown `z` inside `with` become Dynamic!
    Assert(FindDeclByName(&u_with, 1, "inner").Must().storage == BindingStorage.Register)
    Assert(FindResByName(&u_with, 1, "inner").Must().kind == ResolutionKind.Register)
    Assert(FindResByName(&u_with, 1, "x").Must().kind == ResolutionKind.Dynamic)
    Assert(FindResByName(&u_with, 1, "z").Must().kind == ResolutionKind.Dynamic)

    // 2. Sloppy direct `eval(...)` emits `DynEnvKind.EvalVars` + `Static` descriptors, exposes local & outer scopes,
    //    and propagates `uses_dynenv` + synthetic `dynenv` capture to nested closures!
    u_ev := ParseOk(a, "function outer() { let a = 1; function mid() { let b = 2; eval('var c = 3'); return () => b + dynUnknown; } return a; }", false).Must()
    Assert(u_ev.scopes[1].uses_dynenv == false || HasDescriptorKind(&u_ev.scopes[1], DynEnvKind.Static))
    // `outer` scope is exposed to inner `eval` so `a` becomes Cell + Static descriptor
    Assert(FindDeclByName(&u_ev, 1, "a").Must().storage == BindingStorage.Cell)
    Assert(HasDescriptorKind(&u_ev.scopes[1], DynEnvKind.Static))
    // `mid` has sloppy direct `eval`
    Assert(u_ev.scopes[2].uses_dynenv)
    Assert(u_ev.scopes[2].needs_eval_vars)
    Assert(HasDescriptorKind(&u_ev.scopes[2], DynEnvKind.EvalVars))
    Assert(HasDescriptorKind(&u_ev.scopes[2], DynEnvKind.Static))
    Assert(FindDeclByName(&u_ev, 2, "b").Must().storage == BindingStorage.Cell)
    // Arrow inside `mid` inherits `uses_dynenv` and receives synthetic `dynenv` capture, deopting unknown names to Dynamic!
    Assert(u_ev.scopes[3].uses_dynenv)
    var has_synth_dyn := false
    for cap in u_ev.scopes[3].captures {
        if cap.is_synthetic && cap.name_atom == NoAtom {
            has_synth_dyn = true
        }
    }
    Assert(has_synth_dyn)
    Assert(FindResByName(&u_ev, 3, "dynUnknown").Must().kind == ResolutionKind.Dynamic)

    // 3. `(eval)("...")` IS direct eval, whereas `(0, eval)("...")` and `eval?.("...")` are indirect!
    u_paren_ev := ParseOk(a, "function f() { let x = 1; (eval)('x'); return x; }", false).Must()
    Assert(u_paren_ev.scopes[1].needs_eval_vars)
    Assert(u_paren_ev.scopes[1].uses_dynenv)

    u_indir := ParseOk(a, "function f() { let x = 1; (0, eval)('x'); eval?.('x'); return x; }", false).Must()
    Assert(!u_indir.scopes[1].needs_eval_vars)
    Assert(!u_indir.scopes[1].uses_dynenv)
    Assert(FindDeclByName(&u_indir, 1, "x").Must().storage == BindingStorage.Register)

    // 4. Strict direct eval can read and write existing bindings but
    // cannot introduce variable bindings into its caller.
    u_sev := ParseOk(a, "\"use strict\"; function f() { let x = 1; eval('var y = 2'); return x; }", false).Must()
    Assert(!u_sev.scopes[1].needs_eval_vars)
    Assert(u_sev.scopes[1].uses_dynenv)
    Assert(!HasDescriptorKind(&u_sev.scopes[1], DynEnvKind.EvalVars))
    Assert(StaticDescHasName(&u_sev, &u_sev.scopes[1], "x"))
    Assert(FindDeclByName(&u_sev, 1, "x").Must().storage == BindingStorage.Cell)
}

test "scope analysis: a closure in an arrow's parameter default captures the arrow's parameters" (sys: &System) {
    a := sys.arena
    // Bodies 0 script, 1 f, 2 the default `() => a`, 3 the arrow `(a, b = ...) => b`.
    u := ParseOk(a, "function f() { return (a, b = () => a) => b; }", false).Must()
    Assert(u.bodies[2].parent_body_id == 3)
    Assert(FindResByName(&u, 2, "a").Must().kind == ResolutionKind.CapturedValue)
    Assert(FindDeclByName(&u, 3, "a").Must().storage == BindingStorage.CapturedValue)
    // A parameter the arrow's body assigns is a cell for the default's closure.
    u2 := ParseOk(a, "function f() { return (a, b = () => a) => { a = 2; return b; }; }", false).Must()
    Assert(FindResByName(&u2, 2, "a").Must().kind == ResolutionKind.Cell)
    // An object method in a default is re-parented too.
    u3 := ParseOk(a, "const g = (p, q = { m() { return p; } }) => q;", false).Must()
    Assert(u3.bodies[1].parent_body_id == 2)
    Assert(FindResByName(&u3, 1, "p").Must().kind == ResolutionKind.CapturedValue)
}

test "scope descriptors (F13): one per resolution case of with and direct eval (L1-38)" (sys: &System) {
    a := sys.arena
    // A closure created in a `with` body that escapes the frame: its free names resolve
    // through the captured `dynenv` chain; a name it declares itself stays a register.
    u_esc := ParseOk(a, "function f(o) { with (o) { return () => { let own = 1; return own + x; }; } }", false).Must()
    Assert(u_esc.scopes[2].uses_dynenv)
    Assert(FindResByName(&u_esc, 2, "x").Must().kind == ResolutionKind.Dynamic)
    Assert(FindResByName(&u_esc, 2, "own").Must().kind == ResolutionKind.Register)
    var synth := false
    for c in u_esc.scopes[2].captures {
        synth = synth || c.is_synthetic
    }
    Assert(synth)
    // The function's parameter, visible from the `with` body, is a cell its static descriptor names.
    Assert(FindDeclByName(&u_esc, 1, "o").Must().storage == BindingStorage.Cell)
    Assert(StaticDescHasName(&u_esc, &u_esc.scopes[1], "o"))

    // Nested `with`: one With descriptor per `with` scope.
    u_nest := ParseOk(a, "function f(p, q) { with (p) { with (q) { z; } } }", false).Must()
    var with_count := 0
    for d in u_nest.scopes[1].descriptors {
        if d.kind == DynEnvKind.With {
            with_count += 1
        }
    }
    Assert(with_count == 2)
    Assert(FindResByName(&u_nest, 1, "z").Must().kind == ResolutionKind.Dynamic)

    // A `var` written inside a `with` body is looked up through the chain: the object may have the name.
    u_var := ParseOk(a, "function f(o) { var v; with (o) { v = 1; } return v; }", false).Must()
    var saw_dyn_write := false
    var saw_cell_read := false
    for r in u_var.scopes[1].resolutions {
        if r.name_atom == u_var.atoms.Lookup("v") {
            saw_dyn_write = saw_dyn_write || r.kind == ResolutionKind.Dynamic
            saw_cell_read = saw_cell_read || r.kind == ResolutionKind.Cell
        }
    }
    Assert(saw_dyn_write && saw_cell_read)

    // Strict direct eval adds no eval variables but may read every visible binding: a Static descriptor.
    u_sev := ParseOk(a, "'use strict'; function f() { let x = 1; eval('x'); return x; }", false).Must()
    Assert(!u_sev.scopes[1].needs_eval_vars)
    Assert(FindDeclByName(&u_sev, 1, "x").Must().storage == BindingStorage.Cell)
    Assert(StaticDescHasName(&u_sev, &u_sev.scopes[1], "x"))

    // A sloppy direct eval in a nested function makes the outer function's names cells, by static descriptor,
    // while a function beside it, untouched, keeps registers.
    u_side := ParseOk(a, "function f() { let a = 1; function g() { eval(''); } function h() { let b = 2; return b; } return a; }", false).Must()
    Assert(FindDeclByName(&u_side, 1, "a").Must().storage == BindingStorage.Cell)
    Assert(FindDeclByName(&u_side, 3, "b").Must().storage == BindingStorage.Register)
}

test "scope analysis: script top-level declarations are global names (01 EX8, 03 1.5)" (sys: &System) {
    a := sys.arena
    u := ParseOk(a, "var v = 1; let l = 2; const c = 3; class K {} function f() { return v + l + c + K + f; } { let inner = 4; g = () => inner; }", false).Must()
    for name in ["v", "l", "c", "K", "f"] {
        Assert(FindResByName(&u, 1, name).Must().kind == ResolutionKind.Global)
        Assert(FindDeclByName(&u, 0, name).Must().storage == BindingStorage.Global)
    }
    // `let` and `const` keep their TDZ through the global lookup.
    Assert(FindResByName(&u, 1, "l").Must().needs_tdz)
    // A block at script top level is no global scope: its bindings are the script body's own.
    Assert(FindDeclByName(&u, 0, "inner").Must().storage == BindingStorage.CapturedValue)
    // A function's top level is not global.
    u2 := ParseOk(a, "function f() { var v = 1; return () => v; }", false).Must()
    Assert(FindResByName(&u2, 2, "v").Must().kind == ResolutionKind.CapturedValue)
}

test "scope analysis: a class expression in an arrow's parameter default is copied whole" (sys: &System) {
    a := sys.arena
    u := ParseOk(a, "f = (a = class { m() { return a; } static x = 1; static { a; } }) => a;", false).Must()
    // Bodies 0 script, 1 m, 2 the field initializer, 3 the static block, 4 the arrow.
    Assert(u.bodies[1].parent_body_id == 4)
    Assert(u.bodies[3].parent_body_id == 4)
    // The class is made inside `a`'s own default, before `a` is bound (its static
    // block even runs there): no closure of it may capture `a` by value.
    Assert(FindResByName(&u, 1, "a").Must().kind == ResolutionKind.Cell)
    Assert(FindResByName(&u, 3, "a").Must().kind == ResolutionKind.Cell)
}

test "scope analysis: parameters are bound in order, so a closure sees by value only earlier ones (F9)" (sys: &System) {
    a := sys.arena
    // `g` is made before `b` is bound: `b` is a cell (`g()` reads it once bound).
    u := ParseOk(a, "function f(g = () => b, b = 1) { return g(); }", false).Must()
    Assert(FindDeclByName(&u, 1, "b").Must().storage == BindingStorage.Cell)
    // A later parameter's default, and the body, see `a` bound: by value.
    u2 := ParseOk(a, "function f(a, g = () => a) { return () => a; }", false).Must()
    Assert(FindDeclByName(&u2, 1, "a").Must().storage == BindingStorage.CapturedValue)
    // Within one destructuring parameter the names are bound in order too.
    u3 := ParseOk(a, "function f({ g = () => b, b }) { return g(); }", false).Must()
    Assert(FindDeclByName(&u3, 1, "b").Must().storage == BindingStorage.Cell)
    // A catch parameter's pattern likewise; its block sees every name bound.
    u4 := ParseOk(a, "try {} catch ({ g = () => b, b }) { g(); }", false).Must()
    Assert(FindDeclByName(&u4, 0, "b").Must().storage == BindingStorage.Cell)
    u5 := ParseOk(a, "try {} catch ({ b }) { f = () => b; }", false).Must()
    Assert(FindDeclByName(&u5, 0, "b").Must().storage == BindingStorage.CapturedValue)
}

test "scope analysis: a var that is a loop body or a labelled statement is declared (R15)" (sys: &System) {
    a := sys.arena
    u := ParseOk(a, "function f(c) { while (c) var x = 1; do var y; while (c); l: var z; m: function h() {} return x + y + z + h; }", false).Must()
    for name in ["x", "y", "z", "h"] {
        Assert(FindDeclByName(&u, 1, name).Must().storage == BindingStorage.Register)
        Assert(FindResByName(&u, 1, name).Must().kind == ResolutionKind.Register)
    }
}

test "scope analysis: what an arrow's parameters use is the arrow's, not its parent's (03 1.5)" (sys: &System) {
    a := sys.arena
    u := ParseOk(a, "function f() { return (a = this, b = arguments, c = eval('1')) => a; }", false).Must()
    // Bodies 0 script, 1 f, 2 the arrow.
    Assert(u.bodies[2].uses_this && u.bodies[2].uses_arguments && u.bodies[2].has_direct_eval)
    Assert(!u.bodies[1].uses_this && !u.bodies[1].has_direct_eval)
    // The arrow takes them from `f`: `f` makes its arguments object and the arrow captures it.
    Assert(u.scopes[2].captures_arguments)
    Assert(u.scopes[1].args_mode != ArgumentsMode.None)
    // The same through an async arrow's head.
    u2 := ParseOk(a, "function f() { return async (a = this) => a; }", false).Must()
    Assert(u2.bodies[2].uses_this && !u2.bodies[1].uses_this)
}

test "scope analysis: a function declaration of a parameter's name is that parameter (10.2.11)" (sys: &System) {
    a := sys.arena
    u := ParseOk(a, "function f(a) { function a() {} return () => a; }", false).Must()
    var count := 0
    for d in u.scopes[1].decls {
        if d.name_atom == u.atoms.Lookup("a") {
            count += 1
            Assert(d.kind == DeclKind.Param)
            // Bound, then written by the function's instantiation: no closure copies it.
            Assert(d.storage == BindingStorage.Cell)
        }
    }
    Assert(count == 1)
    // Annex B.3.3 still sees the parameter and hoists no block function over it.
    u2 := ParseOk(a, "function f(a) { { function a() {} } return a; }", false).Must()
    for d in u2.scopes[1].decls {
        Assert(!d.is_annex_b_hoisted)
    }
}

test "scope analysis: every binding an eval or with body sees is a cell, wherever it is declared (F13)" (sys: &System) {
    a := sys.arena
    // A declaration after the `eval` or `with` site is visible from it too.
    u := ParseOk(a, "function f(o) { eval('g = () => x'); let x = 1; with (o) { h = () => y; } let y = 2; class K {} }", false).Must()
    for name in ["x", "y", "K"] {
        Assert(FindDeclByName(&u, 1, name).Must().storage == BindingStorage.Cell)
        Assert(StaticDescHasName(&u, &u.scopes[1], name))
    }
    // With non-simple parameters, a sloppy `eval` in the body may declare a `var`
    // that shadows a parameter (10.2.11): the body reads it through the chain.
    u2 := ParseOk(a, "function f(a = 0) { eval('var a = 1'); return a; }", false).Must()
    Assert(FindResByName(&u2, 1, "a").Must().kind == ResolutionKind.Dynamic)
    // With simple parameters the `var` is the parameter itself.
    u3 := ParseOk(a, "function f(a) { eval('var a = 1'); return a; }", false).Must()
    Assert(FindResByName(&u3, 1, "a").Must().kind == ResolutionKind.Cell)
}

test "scope analysis: a var that is a loop body is written on every iteration (F9)" (sys: &System) {
    a := sys.arena
    // A closure made in the loop's head may see a later iteration's write: a cell.
    u := ParseOk(a, "function f(c) { var g; while ((g = () => x, c())) var x = c(); return g; }", false).Must()
    Assert(FindDeclByName(&u, 1, "x").Must().storage == BindingStorage.Cell)
    u2 := ParseOk(a, "function f(c) { var g; do var x = c(); while ((g = () => x, c())); return g; }", false).Must()
    Assert(FindDeclByName(&u2, 1, "x").Must().storage == BindingStorage.Cell)
    // One made after the loop sees every write done: by value.
    u3 := ParseOk(a, "function f(c) { while (c()) var x = c(); return () => x; }", false).Must()
    Assert(FindDeclByName(&u3, 1, "x").Must().storage == BindingStorage.CapturedValue)
}

test "L6-27 scope analysis: shared struct has TDZ lexical binding and is capturable by isolated" (sys: &System) {
    a := sys.arena
    var on := ParseOptions.Default()
    on.experimental_structs = true

    u := ParseScript(a, "s.js", "function f() { shared struct S { x = 1; } return () => new S(); }", on).Must()
    Assert(u.canonical_error.IsNone())
    d := FindDeclByName(&u, 1, "S").Must()
    Assert(d.kind == DeclKind.SharedStruct && d.has_tdz)

    // Heritage TDZ check and isolated capture acceptance.
    u_ext := ParseScript(a, "tdz.js", "function g() { shared struct B extends B {} }", on).Must()
    Assert(u_ext.canonical_error.IsNone())
    Assert(FindResByName(&u_ext, 1, "B").Must().needs_tdz)

    u_iso := ParseScript(a, "iso.js", "function outer() { shared struct Box { v; } return (n) => new Box(n); }", on).Must()
    ana := CheckIsolatedBody(a, &u_iso, 2).Must()
    Assert(ana.captures.Len() == 1 && ana.captures[0].decl_kind == DeclKind.SharedStruct)
}
