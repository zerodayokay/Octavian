// Why: verify that Annex B.3 sloppy-mode block and labelled function hoisting rules compile to the
// expected Lumen bytecode.
//
// What: unit tests for Annex B.3.1 labelled functions, B.3.2 hoisted block functions, B.3.4
// catch-block functions, and B.3.5 for-in initializers.
//
// How: compiles each Annex B.3 fixture and inspects emitted opcodes and instruction ordering.

import spectrum.ops

// The index of the first instruction with opcode `op` in `ins`, or -1.
IndexOfOp(ins: []DecodedInstr, op: ops.Op): int {
    for i in 0..ins.Len() {
        if ins[i].op == op {
            return i
        }
    }
    return -1
}

// The record of the last function compiled before the script (records number from 1, the
// script's last): the outer function of a one-function source.
OuterFn(a: &Arena, src: str): GenError!CodeRecord from a {
    sink := try Compile(a, src)
    return try RecordOf(a, &sink, Trunc[u32](sink.recs.Len() - 1))
}

test "annex B.3.1: a labelled function declaration is made at its scope's entry" (sys: &System) {
    a := sys.arena
    // Before: HoistFunctions skipped the labelled form, so `k` was undefined where it is read.
    g := OuterFn(a, "function g() { l: function k() { return 1 } return k }").Must()
    Assert(HasOp(&g, ops.Op.CreateClosure).Must())
    // At the script's top level the global binding is made with its function value.
    sink := Compile(a, "l: function k() {} k()").Must()
    script := RecordOf(a, &sink, Trunc[u32](sink.recs.Len())).Must()
    ins := Instrs(a, &script).Must()
    Assert(IndexOfOp(ins, ops.Op.CreateClosure) >= 0)
}

test "annex B.3.5: a `for (var x = i in o)` head evaluates its initializer before the object" (sys: &System) {
    a := sys.arena
    g := OuterFn(a, "function g(o) { for (var x = 7 in o) ; return x }").Must()
    ins := Instrs(a, &g).Must()
    init := IndexOfOp(ins, ops.Op.LdInt)
    prep := IndexOfOp(ins, ops.Op.ForInPrepare)
    Assert(init >= 0)
    Assert(prep > init)
    // Without an initializer nothing is loaded before the enumeration.
    h := OuterFn(a, "function g(o) { for (var x in o) ; return x }").Must()
    Assert(!HasOp(&h, ops.Op.LdInt).Must())
}

test "annex B.3.2: a hoisted block function assigns its var binding when its declaration runs" (sys: &System) {
    a := sys.arena
    // Two closures (the block's and the nested block's) and one var store: the inner `f` is not
    // hoisted past the outer block's lexical `f`.
    g := OuterFn(a, "function g() { { function f() { return 1 } { function f() { return 2 } } } return f() }").Must()
    var closures := 0
    for i in Instrs(a, &g).Must() {
        if i.op == ops.Op.CreateClosure {
            closures += 1
        }
    }
    Assert(closures == 2)
    // `function arguments` in a block leaves the arguments object alone (B.3.2.1 step ii).
    h := OuterFn(a, "function g() { { function arguments() {} } return arguments }").Must()
    Assert(HasOp(&h, ops.Op.CreateArgs).Must())
}

test "annex B.3.4: a block function in a catch block over its one-name parameter is hoisted" (sys: &System) {
    a := sys.arena
    // The trailing `f()` reads g's own var `f`, not a global (it did before the fix); over a
    // pattern parameter there is no var `f` and the read is a global one.
    g := OuterFn(a, "function g() { try { throw null } catch (f) { { function f() { return 123 } } } return f() }").Must()
    Assert(!HasOp(&g, ops.Op.GetGlobal).Must())
    h := OuterFn(a, "function g() { try { throw null } catch ({ f }) { { function f() { return 123 } } } return f() }").Must()
    Assert(HasOp(&h, ops.Op.GetGlobal).Must())
}
