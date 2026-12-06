// Why: verify bytecode generation for named function expressions, TDZ-capable local cells, and
// script-level global lexical declarations.
//
// What: RecordIn helper and unit tests for LdCallee, checked local-cell ops, and
// DeclareGlobals/InitGlobalLexical.
//
// How: compiles small fixtures and verifies the exact opcodes and GlobalDecls entries emitted.

import spectrum.ops

// Record `i` (1-based, children first) of `src`.
RecordIn(a: &Arena, src: str, i: u32): GenError!CodeRecord from a {
    sink := try Compile(a, src)
    return try RecordOf(a, &sink, i)
}

test "a named function expression's own name reads the callee and is captured by value in nested code (15.2.5)" (sys: &System) {
    a := sys.arena
    // Children first: g is record 1, the script record 2.
    sink := try Compile(a, "var f = function g(n) { return n ? g(n - 1) : 0; };")
    g := try RecordOf(a, &sink, 1)
    Assert(try HasOp(&g, ops.Op.LdCallee))
    nsink := try Compile(a, "var f = function g() { return () => g(); };")
    arrow := try RecordOf(a, &nsink, 1)
    outer := try RecordOf(a, &nsink, 2)
    Assert((try HasOp(&outer, ops.Op.LdCallee)) && (try HasOp(&arrow, ops.Op.LdCapture)) && !(try HasOp(&arrow, ops.Op.LdCallee)))
    // A name the body does not use binds nothing and loads no callee.
    unused := try FirstFn(a, "var f = function g(n) { return n; };")
    Assert(!(try HasOp(&unused, ops.Op.LdCallee)))
    // Uses that only a shadowing binding answers compile (Prism declares the name on an atom match, so the callee
    // may be loaded and not read).
    _ = try Compile(a, "var f = function g() { { let g = 1; return g; } };")
    _ = try Compile(a, "var f = function g() { return function (g) { return g; }; };")
}

test "a write to a function expression's own name does nothing in sloppy code and throws a TypeError in strict code" (sys: &System) {
    a := sys.arena
    s := try FirstFn(a, "var f = function g() { g = 1; return g; };")
    Assert((try HasOp(&s, ops.Op.LdCallee)) && !(try HasOp(&s, ops.Op.ThrowConstAssign)))
    t := try FirstFn(a, "var f = function g() { 'use strict'; g = 1; return g; };")
    Assert(try HasOp(&t, ops.Op.ThrowConstAssign))
}

test "a TDZ-capable local cell is read and written checked (LB2)" (sys: &System) {
    a := sys.arena
    // Children first: the arrow is record 1, `f` record 2.
    ld := ops.Op.LdLocalCellChecked
    // Every read of a TDZ-capable cell is checked, even after its declaration.
    rec := try RecordIn(a, "function f() { let x = 1; g = () => { x = 2 }; return x }", 2)
    Assert((try HasOp(&rec, ld)) && !(try HasOp(&rec, ops.Op.LdLocalCell)))
    r := try RecordIn(a, "function f() { h(x); let x = 1; g = () => { x = 2 } }", 2)
    Assert(try HasOp(&r, ld))
    w := try RecordIn(a, "function f() { x = 0; let x = 1; g = () => x }", 2)
    Assert(try HasOp(&w, ops.Op.StLocalCellChecked))
    // A `const` assignment checks the TDZ first (a ReferenceError), then throws the TypeError.
    c := try RecordIn(a, "function f() { x = 0; const x = 1; g = () => x }", 2)
    ins := try Instrs(a, &c)
    Assert(IndexOf(ins, ld) >= 0 && IndexOf(ins, ld) < IndexOf(ins, ops.Op.ThrowConstAssign))
    // A `var` cell can never be in its TDZ: unchecked.
    v := try RecordIn(a, "function f() { var x = 1; g = () => { x = 2 }; return x }", 2)
    Assert((try HasOp(&v, ops.Op.LdLocalCell)) && !(try HasOp(&v, ld)))
    _ = try Compile(a, "function f(a = b, b) { b = 1; return () => b }")
}

test "a script's top-level let and const are declared by DeclareGlobals and initialized by InitGlobalLexical (16.1.7)" (sys: &System) {
    a := sys.arena
    let_src := "let x = 1; x + 1;"
    const_src := "const y = 2; y = 3;"
    init := ops.Op.InitGlobalLexical
    s := try ScriptOf(a, let_src)
    ins := try Instrs(a, &s)
    d := IndexOf(ins, ops.Op.DeclareGlobals)
    i := IndexOf(ins, init)
    // Declared (in its TDZ) before it is initialized, then read through the global IC, which checks the TDZ.
    Assert(d >= 0 && d < i && i < IndexOf(ins, ops.Op.GetGlobal))
    Assert(!(try HasOp(&s, ops.Op.SetGlobal)))
    // A later assignment to a const is SetGlobal's to refuse at run time (its TDZ check comes first).
    c := try ScriptOf(a, const_src)
    Assert((try HasOp(&c, init)) && (try HasOp(&c, ops.Op.SetGlobal)) && !(try HasOp(&c, ops.Op.ThrowConstAssign)))
}
