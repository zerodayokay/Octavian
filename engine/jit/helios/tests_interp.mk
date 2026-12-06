// Why: The Helios IR reference interpreter must faithfully execute checks, eager/lazy exits, frame-state chains, and overflow-checked int32 operations.
// What: `HtW`, `HtObj`, `HtArg`, `HtState`, `HtInputs`, `HtRunOn`, `HtCheckCase`, `HtChecked`, and 3 `test` blocks covering check failures, every `CheckKind`, and int32 overflow exits.
// How: Constructs single-check and checked-arithmetic graphs and verifies exact `OutcomeKind`, exit `CheckKind`, frame-state values, and overflow behavior.

import helios_ir
import layout
import oct_heap.word

// The value word of int32 `n`.
HtW(n: i32): u64 {
    return word.BoxInt32(n)
}

// An object reference word with cage index `idx`.
HtObj(idx: u32): u64 {
    return (u64(word.TagObject) << 48) | u64(idx)
}

// Parameter `i` (argument i) of the entry block.
HtArg(g: mut helios_ir.Graph, b: helios_ir.BlockId, i: u64): layout.CompileError!helios_ir.NodeId {
    return try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + i, helios_ir.NoInputs)
}

// A frame state at (code 0, `offset`) naming `v` for every header cell and one register.
HtState(g: mut helios_ir.Graph, offset: u32, v: helios_ir.NodeId): layout.CompileError!helios_ir.FrameStateId {
    return try g.InternFrameState(0, offset, helios_ir.NoFrameState, helios_ir.NoReg, [v, v, v, v, v][..])
}

// The parameter values of a call with arguments `x` and `y`: closure, new_target, argc, this, then the arguments
// (`Param`'s slots).
HtInputs(x: u64, y: u64): [6]u64 {
    return [word.Undefined, word.Undefined, 2, word.Undefined, x, y]
}

// Runs `g` on arguments `args` (two) with a fresh model of seed 7 and a fuel of 10,000.
HtRunOn(a: &Arena, g: &helios_ir.Graph, args: []u64): layout.CompileError!Outcome from a {
    var m := try Model.New(a, 7, 10000)
    ins := HtInputs(args[0], args[1])
    return try Run(a, g, ins[..], mut m)
}

test "L7-31 interpreter: a failing Check reports its exit, its kind and every frame of its frame state" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b := try g.AddBlock()
    p0 := try HtArg(mut g, b, 0)
    p1 := try HtArg(mut g, b, 1)
    outer := try g.InternFrameState(0, 10, helios_ir.NoFrameState, 2, [p0, p0, p0, p0, p1][..])
    inner := try g.InternFrameState(1, 3, outer, helios_ir.NoReg, [p1, p1, p1, p1, helios_ir.NoNode, p0][..])
    chk := try g.AddImm(b, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [p0][..])
    try g.SetCheckKind(chk, helios_ir.CheckKind.Int32)
    try g.SetFrameState(chk, inner)
    _ = try g.SetReturn(b, p0)
    ok := try HtRunOn(&arena, &g, [HtW(5), HtW(6)][..])
    Assert(ok.kind == OutcomeKind.Returned && ok.value == HtW(5))
    ex := try HtRunOn(&arena, &g, [word.Undefined, HtW(6)][..])
    Assert(ex.kind == OutcomeKind.Exited && ex.check == helios_ir.CheckKind.Int32 && ex.node == chk)
    Assert(ex.frames.Len() == 2)
    f0 := &ex.frames[0]
    Assert(f0.code == 1 && f0.offset == 3 && f0.pending == helios_ir.NoReg && f0.values.Len() == 6)
    Assert(f0.values[0] == HtW(6) && f0.values[4] == word.OptimizedOut && f0.values[5] == word.Undefined)
    f1 := &ex.frames[1]
    Assert(f1.code == 0 && f1.offset == 10 && f1.pending == 2 && f1.values[4] == HtW(6))
    // The same exit from the same inputs is the same outcome; another input's is not.
    again := try HtRunOn(&arena, &g, [word.Undefined, HtW(6)][..])
    Assert(again.Same(&ex) && !again.Same(&ok))
    other := try HtRunOn(&arena, &g, [word.Undefined, HtW(7)][..])
    Assert(!other.Same(&ex))
}

// One check test: the op, its immediate, how its operands come from the two parameters, a passing and a failing
// pair of inputs, and the header word the model holds for object 9 (`which`, `value`), if the check reads one.
struct HtCheckCase {
    op: helios_ir.Op
    imm: u64
    form: u8
    pass0: u64
    fail0: u64
    which: u64
    value: u64
}

// Operand forms: 0 the tagged parameter; 1 its cage index; 2 the parameter unboxed as an int32 and the second
// unboxed as a uint32; 3 the parameter unboxed as a bit.
HtCheckOperands(g: mut helios_ir.Graph, b: helios_ir.BlockId, form: u8, p0: helios_ir.NodeId, p1: helios_ir.NodeId): layout.CompileError![2]helios_ir.NodeId {
    return match form {
        1 { [try g.Add(b, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p0][..]), helios_ir.NoNode] }
        2 {
            i := try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p0][..])
            n := try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p1][..])
            [i, try g.Add(b, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [n][..])]
        }
        3 { [try g.Add(b, helios_ir.Op.UnboxBit, helios_ir.Rep.Bit, [p0][..]), helios_ir.NoNode] }
        _ { [p0, helios_ir.NoNode] }
    }
}

// Builds the graph of `k`, runs it on a pass and a fail input, and checks both outcomes.
HtRunCheckCase(a: &Arena, k: HtCheckCase): layout.CompileError!bool {
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    p0 := try HtArg(mut g, b, 0)
    p1 := try HtArg(mut g, b, 1)
    ops := try HtCheckOperands(mut g, b, k.form, p0, p1)
    ins: []helios_ir.NodeId = if ops[1] == helios_ir.NoNode { ops[0..1] } else { ops[..] }
    chk := try g.Add(b, k.op, helios_ir.Rep.None, ins)
    // A shape check's immediate names a run of this graph's extra words: the ids 11, 12 and 13.
    imm := if k.op == helios_ir.Op.CheckShape { try g.AddExtra([u32(11), 12, 13][..]) } else { k.imm }
    try g.SetImm(chk, imm)
    try g.SetCheckKind(chk, helios_ir.CheckKind.CaseMiss)
    try g.SetFrameState(chk, try HtState(mut g, 4, p0))
    _ = try g.SetReturn(b, p0)
    var results: [2]bool = [false, false]
    for i, input in [k.pass0, k.fail0] {
        var m := try Model.New(a, 7, 1000)
        try m.Write(ModelClass.Header, 9, k.which, helios_ir.LocSet.Empty(), k.value)
        params := HtInputs(input, HtW(3))
        o := try Run(a, &g, params[..], mut m)
        results[i] = if i == 0 { o.kind == OutcomeKind.Returned } else { o.kind == OutcomeKind.Exited && o.check == helios_ir.CheckKind.CaseMiss && o.frames.Len() == 1 && o.frames[0].offset == 4 }
    }
    return results[0] && results[1]
}

test "L7-31 interpreter: every check passes on its passing input and exits on its failing one" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    t := u64(u8(helios_ir.TagKind.String))
    cases := [
        HtCheckCase(op: helios_ir.Op.Guard, imm: 0, form: 3, pass0: word.True, fail0: word.False, which: 0, value: 0),
        HtCheckCase(op: helios_ir.Op.CheckTag, imm: t, form: 0, pass0: 0xFFFC_0000_0000_0001, fail0: HtW(1), which: 0, value: 0),
        HtCheckCase(op: helios_ir.Op.CheckShape, imm: 0, form: 1, pass0: HtObj(9), fail0: HtObj(8), which: HeaderShape, value: 12),
        HtCheckCase(op: helios_ir.Op.CheckElementsKind, imm: 4, form: 1, pass0: HtObj(9), fail0: HtObj(8), which: HeaderKind, value: 4),
        HtCheckCase(op: helios_ir.Op.CheckBounds, imm: 0, form: 2, pass0: HtW(2), fail0: HtW(-1), which: 0, value: 0),
        HtCheckCase(op: helios_ir.Op.CheckNotHole, imm: 0, form: 0, pass0: word.Null, fail0: word.Hole, which: 0, value: 0),
        HtCheckCase(op: helios_ir.Op.CheckFunction, imm: 77, form: 0, pass0: HtObj(9), fail0: HtObj(8), which: HeaderFunction, value: 77),
        HtCheckCase(op: helios_ir.Op.CheckSameRealm, imm: 0, form: 0, pass0: HtObj(9), fail0: HtObj(8), which: HeaderRealm, value: ModelRealm),
        HtCheckCase(op: helios_ir.Op.CheckNotDetached, imm: 0, form: 1, pass0: HtObj(9), fail0: HtObj(8), which: HeaderDetached, value: 0),
        HtCheckCase(op: helios_ir.Op.CheckBrandRange, imm: (u64(100) << 32) | 200, form: 1, pass0: HtObj(9), fail0: HtObj(8), which: HeaderBrand, value: 150),
    ]
    for i, k in cases {
        if !(try HtRunCheckCase(&arena, k)) {
            Panic(try sys.arena.Fmt("check case {i} failed", (i)))
        }
    }
}

// Runs `op` on int32 parameters `x` and `y` with its check kind NoOverflow: the boxed result, or the exit.
HtChecked(a: &Arena, op: helios_ir.Op, x: i32, y: i32): layout.CompileError!Outcome from a {
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    p0 := try HtArg(mut g, b, 0)
    p1 := try HtArg(mut g, b, 1)
    i := try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p0][..])
    j := try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p1][..])
    pair := [i, j]
    ins: []helios_ir.NodeId = if op == helios_ir.Op.Int32NegChecked { pair[0..1] } else { pair[..] }
    c := try g.Add(b, op, helios_ir.Rep.Int32, ins)
    try g.SetCheckKind(c, helios_ir.CheckKind.NoOverflow)
    try g.SetFrameState(c, try HtState(mut g, 0, p0))
    r := try g.Add(b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [c][..])
    _ = try g.SetReturn(b, r)
    return try HtRunOn(a, &g, [HtW(x), HtW(y)][..])
}

// True when `o` returned `n`.
HtReturnedInt(o: &Outcome, n: i32): bool {
    return o.kind == OutcomeKind.Returned && o.value == HtW(n)
}

// True when `o` exited with NoOverflow.
HtOverflowed(o: &Outcome): bool {
    return o.kind == OutcomeKind.Exited && o.check == helios_ir.CheckKind.NoOverflow
}

test "L7-31 interpreter: overflow-checked int32 ops give the value or exit with NoOverflow" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    Assert(HtReturnedInt(&(try HtChecked(a, helios_ir.Op.Int32AddChecked, 2147483646, 1)), 2147483647))
    Assert(HtOverflowed(&(try HtChecked(a, helios_ir.Op.Int32AddChecked, 2147483647, 1))))
    Assert(HtReturnedInt(&(try HtChecked(a, helios_ir.Op.Int32SubChecked, -2147483647, 1)), -2147483648))
    Assert(HtOverflowed(&(try HtChecked(a, helios_ir.Op.Int32SubChecked, -2147483648, 1))))
    Assert(HtReturnedInt(&(try HtChecked(a, helios_ir.Op.Int32MulChecked, -65536, 32768)), -2147483648))
    Assert(HtOverflowed(&(try HtChecked(a, helios_ir.Op.Int32MulChecked, 65536, 32768))))
    Assert(HtReturnedInt(&(try HtChecked(a, helios_ir.Op.Int32NegChecked, 2147483647, 0)), -2147483647))
    Assert(HtOverflowed(&(try HtChecked(a, helios_ir.Op.Int32NegChecked, -2147483648, 0))))
    Assert(HtReturnedInt(&(try HtChecked(a, helios_ir.Op.Int32DivChecked, -8, 2)), -4))
    Assert(HtOverflowed(&(try HtChecked(a, helios_ir.Op.Int32DivChecked, 7, 2))))
    Assert(HtOverflowed(&(try HtChecked(a, helios_ir.Op.Int32DivChecked, -2147483648, -1))))
    Assert(HtReturnedInt(&(try HtChecked(a, helios_ir.Op.Int32ModChecked, -7, 2)), -1))
    Assert(HtOverflowed(&(try HtChecked(a, helios_ir.Op.Int32ModChecked, 7, 0))))
}
