// Why: Exit-descriptor encoding and validation must remain fast and compact at realistic function sizes with nested inlined frames.
// What: `ExitBench`, `ExitBenchBuild`, `ExitBenchRoundTrip`, `ExitBenchDeltas`, `ExitBenchEncode`, `ExitBenchDecode`, 1 round-trip `test` block, and 2 benchmark `test` blocks (`ExitBenchEncode`, `ExitBenchDecode`).
// How: Generates a 64-bytecode, 152-exit fixture (with two guards per bytecode, delta-sharing candidates, lazy call exits, and an inlined callee) and uses stack-backed `mem.Fixed` arenas for benchmark repetitions that receive no `System`.

import helios_ir
import layout
import std.mem
import std.testing

const ExitBenchPcs: int = 64
const ExitBenchRegs: int = 12
const ExitBenchInlRegs: int = 6
const ExitBenchInlFrom: int = 32
const ExitBenchInlTo: int = 48
const ExitBenchMaxRecipes: int = 4 + ExitBenchRegs + 4 + ExitBenchInlRegs

// The generated function.
view struct ExitBench {
    g: helios_ir.Graph
    f: helios_ir.MachFunc
    alloc: helios_ir.MachAlloc
    nexits: int
}

// True when register `r` is live at bytecode `pc`: a fifth of the registers are dead, and which changes every
// fourth bytecode.
ExitBenchLive(r: int, pc: int): bool {
    return (r * 7 + pc / 4) % 5 != 0
}

// The recipe of live register `r` at bytecode `pc`; `call` when every value is in its slot (after a call).
ExitBenchReg(r: int, pc: int, call: bool): helios_ir.Recipe {
    o := helios_ir.TagKind.Object
    int32 := r % 3 == 1
    home := Trunc[i32](-5 - r)
    if call {
        return ExitTR(if int32 { helios_ir.RecipeTag.SlotI32 } else { helios_ir.RecipeTag.Slot }, 0, o, home)
    }
    if r == ExitBenchRegs - 1 {
        return ExitTR(helios_ir.RecipeTag.Xmm, Trunc[u8](pc % 15), o, 0)
    }
    if r == pc % ExitBenchRegs || r == (pc + ExitBenchRegs - 1) % ExitBenchRegs {
        scratch := [helios_ir.Gpr.Rax, helios_ir.Gpr.Rcx, helios_ir.Gpr.Rdx, helios_ir.Gpr.R8, helios_ir.Gpr.R9]
        return ExitTG(if int32 { helios_ir.RecipeTag.RegI32 } else { helios_ir.RecipeTag.Reg }, scratch[(pc + r) % 5])
    }
    if r < 5 {
        saved := [helios_ir.Gpr.Rbx, helios_ir.Gpr.Rsi, helios_ir.Gpr.Rdi, helios_ir.Gpr.R12, helios_ir.Gpr.R13]
        return ExitTG(if int32 { helios_ir.RecipeTag.RegI32 } else { helios_ir.RecipeTag.Reg }, saved[r])
    }
    return ExitTR(if int32 { helios_ir.RecipeTag.SlotI32 } else { helios_ir.RecipeTag.Slot }, 0, o, home)
}

// Appends one frame's values (`p` live, `NoNode` dead) of `nregs` registers at bytecode `pc`.
ExitBenchValues(vals: mut List[helios_ir.NodeId], p: helios_ir.NodeId, nregs: int, pc: int): OutOfMemory!void {
    vals.Clear()
    for _ in 0..4 {
        try vals.Push(p)
    }
    for r in 0..nregs {
        try vals.Push(if ExitBenchLive(r, pc) { p } else { helios_ir.NoNode })
    }
}

// Appends one frame's recipes of `nregs` registers at bytecode `pc` to `out`.
ExitBenchFrame(out: mut List[helios_ir.Recipe], nregs: int, pc: int, call: bool): OutOfMemory!void {
    o := helios_ir.TagKind.Object
    try out.Push(ExitTR(helios_ir.RecipeTag.Slot, 0, o, helios_ir.SlotClosure))
    try out.Push(if nregs == ExitBenchRegs { ExitTP(helios_ir.RecipeTag.Keep) } else { helios_ir.Recipe.Constant(0) })
    try out.Push(ExitTP(helios_ir.RecipeTag.Undefined))
    try out.Push(ExitTR(helios_ir.RecipeTag.Slot, 0, o, -4))
    for r in 0..nregs {
        try out.Push(if ExitBenchLive(r, pc) { ExitBenchReg(r, pc, call) } else { ExitTP(helios_ir.RecipeTag.Undefined) })
    }
}

// The frame state of an exit at bytecode `pc` (the inlined callee's inside its range) and its recipes into `out`;
// `lazy` for a call's lazy exit, whose state resumes after the call with its destination pending.
ExitBenchState(g: mut helios_ir.Graph, vals: mut List[helios_ir.NodeId], out: mut List[helios_ir.Recipe], p: helios_ir.NodeId, argc: helios_ir.NodeId, inline_argc: helios_ir.NodeId, pc: int, lazy: bool): layout.CompileError!helios_ir.FrameStateId {
    out.Clear()
    inl := pc >= ExitBenchInlFrom && pc < ExitBenchInlTo && !lazy
    opc := if inl { ExitBenchInlFrom - 1 } else { pc }
    ExitBenchValues(vals, p, ExitBenchRegs, opc) else { fail layout.CompileError.Internal() }
    vals[helios_ir.FsArgc] = argc
    pending := if inl { u32(3) } else if lazy { Trunc[u32](1 + pc % ExitBenchRegs) } else { helios_ir.NoReg }
    if pending != helios_ir.NoReg {
        vals[helios_ir.FsThis + int(pending)] = helios_ir.NoNode
    }
    offset := Trunc[u32](4 * opc + if lazy { 4 } else { 0 })
    var fs := try g.InternFrameState(0, offset, helios_ir.NoFrameState, pending, vals.Items())
    ExitBenchFrame(out, ExitBenchRegs, opc, inl || lazy) else { fail layout.CompileError.Internal() }
    if pending != helios_ir.NoReg {
        out[helios_ir.FsThis + int(pending)] = ExitTP(helios_ir.RecipeTag.Undefined)
    }
    if inl {
        ExitBenchValues(vals, p, ExitBenchInlRegs, pc) else { fail layout.CompileError.Internal() }
        vals[helios_ir.FsArgc] = inline_argc
        fs = try g.InternFrameState(1, Trunc[u32](4 * (pc - ExitBenchInlFrom)), fs, helios_ir.NoReg, vals.Items())
        ExitBenchFrame(out, ExitBenchInlRegs, pc, false) else { fail layout.CompileError.Internal() }
    }
    return fs
}

// Builds the generated function in `a`.
ExitBenchBuild(a: &Arena): layout.CompileError!ExitBench from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    inline_argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 2, helios_ir.NoInputs)
    var vals := List[helios_ir.NodeId].New(a)
    var out := List[helios_ir.Recipe].New(a)
    // Each exit: its node, its frame state, its recipes (a run of `all`).
    var nodes := List[helios_ir.NodeId].New(a)
    var states := List[helios_ir.FrameStateId].New(a)
    var all := List[helios_ir.Recipe].New(a)
    var runs := List[u32].New(a)
    kinds := [helios_ir.CheckKind.Int32, helios_ir.CheckKind.Shape, helios_ir.CheckKind.Int32]
    for pc in 0..ExitBenchPcs {
        nguards := if pc % 4 == 0 { 3 } else { 2 }
        for k in 0..nguards + (if pc % 8 == 7 { 1 } else { 0 }) {
            lazy := k == nguards
            fs := try ExitBenchState(mut g, mut vals, mut out, p, argc, inline_argc, pc, lazy)
            n := try g.Add(b0, if lazy { helios_ir.Op.CallJs } else { helios_ir.Op.Guard }, helios_ir.Rep.Tagged, [p][..])
            try g.SetFrameState(n, fs)
            if !lazy {
                try g.SetCheckKind(n, kinds[k])
            }
            nodes.Push(n) else { fail layout.CompileError.Internal() }
            states.Push(fs) else { fail layout.CompileError.Internal() }
            runs.Push(Trunc[u32](all.Len())) else { fail layout.CompileError.Internal() }
            for r in out.Items() {
                all.Push(r) else { fail layout.CompileError.Internal() }
            }
        }
    }
    runs.Push(Trunc[u32](all.Len())) else { fail layout.CompileError.Internal() }
    nexits := nodes.Len()
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    _ = try f.AddConst(2, helios_ir.Rep.Word64)
    _ = try f.StartBlock(b0)
    for k, n in nodes.Items() {
        lazy := g.Op(n) == helios_ir.Op.CallJs
        last := if k == nexits - 1 { helios_ir.InstTerminator } else { 0 }
        i := try f.AddInst(0, 0, (if lazy { helios_ir.InstLazyExit | helios_ir.InstCallJs | helios_ir.InstSafepoint } else { helios_ir.InstExit }) | last, helios_ir.RegSet.None())
        try f.SetInstNode(i, n)
        try f.SetInstState(i, states[k])
        if lazy {
            try f.DefFixed(try f.AddVreg(helios_ir.Rep.Tagged, n), helios_ir.Location.InGpr(helios_ir.Gpr.Rax))
        }
    }
    try f.Finish(a)
    var b := try helios_ir.MachAllocBuild.New(a, &f)
    for k, n in nodes.Items() {
        i := Trunc[u32](k)
        if g.Op(n) == helios_ir.Op.CallJs {
            try b.SetOperandLoc(&f, i, 0, helios_ir.Location.InGpr(helios_ir.Gpr.Rax))
        }
        fs := states[k]
        nframes := if g.FrameStateAt(fs).parent == helios_ir.NoFrameState { u32(1) } else { u32(2) }
        try b.AddExit(i, fs, nframes, all.Items()[int(runs[k])..int(runs[k + 1])])
    }
    b.SetFrameSlots(Trunc[u32](ExitBenchRegs + 1))
    alloc := try b.Finish(a)
    return ExitBench(g: g, f: f, alloc: alloc, nexits: nexits)
}

// True when every exit of `t`'s encoding decodes to its own recipes and, for a lazy exit, its result in rax.
ExitBenchRoundTrip(t: &ExitBench, enc: &ExitEncoding): bool {
    tab := ExitTable.Open(enc.Bytes()) else { return false }
    for xi in 0..t.alloc.ExitCount() {
        x := t.alloc.ExitAt(xi)
        d := tab.Descriptor(int(enc.DescriptorOf(x.inst))) else { return false }
        lazy := t.g.Op(t.f.InstAt(x.inst).node) == helios_ir.Op.CallJs
        if !ExitGenDecodes(&tab, &d, t.alloc.ExitRecipes(x), lazy) {
            return false
        }
    }
    return true
}

// The number of delta descriptors of a stream.
ExitBenchDeltas(enc: &ExitEncoding): int {
    var n := 0
    for k in 0..enc.Count() {
        off := ExitU32At(enc.Bytes(), 4 + 4 * k) else { return -1 }
        if (enc.Bytes()[int(off)] & ExitFlagBase) != 0 {
            n += 1
        }
    }
    return n
}

test "L5-13 exits at scale: 152 exits of a 64-bytecode function round-trip; the stream's size" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    t := try ExitBenchBuild(&arena)
    enc := try ExitEncode(&t.g, &t.f, &t.alloc, &arena)
    Assert(t.nexits == 152 && ExitBenchRoundTrip(&t, &enc))
    // Equal guards share, and a guard of another kind at one state is a delta of its first.
    deltas := ExitBenchDeltas(&enc)
    Assert(enc.Count() < t.nexits && deltas > 0)
    bytes := enc.Bytes().Len()
    try sys.Print("exits {e}, descriptors {d} ({x} deltas), stream {b} bytes: {pe} per exit, {pd} per descriptor\n", (e: t.nexits, d: enc.Count(), x: deltas, b: bytes, pe: bytes / t.nexits, pd: bytes / enc.Count()))
}

// The fixture's and the encoder's stack buffers.
const ExitBenchFixtureBuffer: int = 768 * 1024
const ExitBenchEncodeBuffer: int = 128 * 1024

// One timed repetition: the encoding of `t` in a fresh arena over `buf`; false when it does not fit or misses an
// exit.
ExitBenchEncodeOnce(t: &ExitBench, buf: mut []u8): bool {
    ef := mem.Fixed.New(buf)
    var ea := Arena.NewIn(ef.Alloc()) else { return false }
    defer ea.Free()
    enc := ExitEncode(&t.g, &t.f, &t.alloc, &ea) else { return false }
    return enc.DescriptorOf(Trunc[u32](t.nexits - 1)) != helios_ir.NoMachIndex
}

ExitBenchEncode(n: int) {
    var fbuf: [ExitBenchFixtureBuffer]u8 = [0; ExitBenchFixtureBuffer]
    var ebuf: [ExitBenchEncodeBuffer]u8 = [0; ExitBenchEncodeBuffer]
    ff := mem.Fixed.New(mut fbuf[..])
    var fa := Arena.NewIn(ff.Alloc()) else { return }
    defer fa.Free()
    t := ExitBenchBuild(&fa) else {
        // INVARIANT EXB0: the fixture buffer holds the generated function; none would time nothing.
        Assert(false)
        return
    }
    for _ in 0..n {
        ok := ExitBenchEncodeOnce(&t, mut ebuf[..])
        // INVARIANT EXB1: the encoder buffer holds one encoding of every exit; less would time less than it claims.
        Assert(ok)
    }
}

test "L5-13 bench: encode the exits of a 64-bytecode function (152 exits)" {
    testing.Bench(ExitBenchEncode)
}

// The recipes of every descriptor of `tab`, each validated and then walked once, as the shim does per exit; -1 when
// one is refused.
ExitBenchWalk(tab: &ExitTable): int {
    var recipes := 0
    for i in 0..tab.Count() {
        d := tab.Descriptor(i) else { return -1 }
        var fc := tab.Frames(&d)
        for fc.Next().IsSome() {
            for fc.Recipe().IsSome() {
                recipes += 1
            }
        }
    }
    return recipes
}

ExitBenchDecode(n: int) {
    var fbuf: [ExitBenchFixtureBuffer]u8 = [0; ExitBenchFixtureBuffer]
    ff := mem.Fixed.New(mut fbuf[..])
    var fa := Arena.NewIn(ff.Alloc()) else { return }
    defer fa.Free()
    t := ExitBenchBuild(&fa) else {
        // INVARIANT EXB0: the fixture buffer holds the generated function.
        Assert(false)
        return
    }
    enc := ExitEncode(&t.g, &t.f, &t.alloc, &fa) else {
        // INVARIANT EXB0: and its encoding.
        Assert(false)
        return
    }
    tab := ExitTable.Open(enc.Bytes()) else { return }
    for _ in 0..n {
        // INVARIANT EXB2: every descriptor of the encoder's output decodes.
        Assert(ExitBenchWalk(&tab) > 0)
    }
}

test "L5-13 bench: validate and walk every descriptor of the 64-bytecode function" {
    testing.Bench(ExitBenchDecode)
}
