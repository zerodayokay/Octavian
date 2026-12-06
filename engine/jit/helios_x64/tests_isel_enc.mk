// Why: verifies straight-line machine encoding and move resolution in isel_enc.mk and
// isel_enc_vec.mk under both baseline SSE2 and v3 AVX2 feature sets.
// What: 7 unit tests covering all straight-line MopX64 rows, feature gating, constant
// materialization, slot-swap scratch moves, pinned-reg rejection, and conversion zeroing.
// How: exercises IselEncode and IselEncMove directly against expected failure/encode rules.

import helios
import helios_ir
import layout
import oct_heap.word
import oct_platform.cpu
import masm_x64

// A general register location.
IselTG(r: helios_ir.Gpr): helios_ir.Location {
    return helios_ir.Location.InGpr(r)
}

// An XMM register location.
IselTX(x: u8): helios_ir.Location {
    return helios_ir.Location.InXmm(x)
}

// Appends a fixed operand of vreg `v` at `loc` to the last instruction of `f`.
IselTOp(f: mut helios_ir.MachFunc, v: helios_ir.Vreg, def: bool, loc: helios_ir.Location): layout.CompileError!void {
    kind := if def { helios_ir.OperandKind.Def } else { helios_ir.OperandKind.Use }
    try f.AddOperand(helios_ir.MachOperand(vreg: v, kind: kind, pos: helios_ir.OperandPos.Early, constraint: helios_ir.Constraint.Fixed, aux: 0, loc: loc))
}

// True for the rows whose def is a general register though the row is an XMM one.
IselTGprDef(op: MopX64): bool {
    return op == MopX64.MovqFromXmm || op == MopX64.MovdFromXmm || op == MopX64.Cvttsd2si32 || op == MopX64.Cvttsd2si64
}

// True for the rows whose use is a general register though the row is an XMM one.
IselTGprUse(op: MopX64): bool {
    return op == MopX64.MovqToXmm || op == MopX64.MovdToXmm || op == MopX64.Cvtsi2sd32 || op == MopX64.Cvtsi2sd64
}

// The operand locations of a sample instruction of row `info` (a `Var` row by its line).
IselTSample(a: &Arena, info: &MopInfo): layout.CompileError!List[helios_ir.Location] from a {
    var ls := List[helios_ir.Location].New(a)
    x := IselIsXmmRow(info.op)
    d := if x && !IselTGprDef(info.op) { IselTX(1) } else { IselTG(helios_ir.Gpr.Rsi) }
    u := if x && !IselTGprUse(info.op) { IselTX(2) } else { IselTG(helios_ir.Gpr.Rdi) }
    u2 := if x { IselTX(3) } else { IselTG(helios_ir.Gpr.R8) }
    base := IselTG(helios_ir.Gpr.R9)
    var w := List[helios_ir.Location].New(a)
    match info.shape {
        .None {}
        .D {
            try IselTPush(mut w, [d][..])
        }
        .U {
            try IselTPush(mut w, [u][..])
        }
        .DU {
            try IselTPush(mut w, [d, u][..])
        }
        .DUU {
            try IselTPush(mut w, [d, u, u2][..])
        }
        .UU {
            try IselTPush(mut w, [u, u2][..])
        }
        .DA {
            try IselTPush(mut w, [d, base][..])
        }
        .UA {
            try IselTPush(mut w, [u, base][..])
        }
        .DX {
            try IselTPush(mut w, [d, IselTG(helios_ir.Gpr.R10)][..])
        }
        .UX {
            try IselTPush(mut w, [u, IselTG(helios_ir.Gpr.R10)][..])
        }
        .Var {
            try IselTPush(mut w, try IselTVar(a, info.op, d, u, u2, base))
        }
    }
    for l in w.Items() {
        ls.Push(l) else { fail layout.CompileError.Internal() }
    }
    return ls
}

// Appends `ls` to `w`.
IselTPush(w: mut List[helios_ir.Location], ls: []helios_ir.Location): layout.CompileError!void {
    for l in ls {
        w.Push(l) else { fail layout.CompileError.Internal() }
    }
}

// The sample operands of a `Var` row, by its line.
IselTVar(a: &Arena, op: MopX64, d: helios_ir.Location, u: helios_ir.Location, u2: helios_ir.Location, base: helios_ir.Location): layout.CompileError![]helios_ir.Location from a {
    rax := IselTG(helios_ir.Gpr.Rax)
    rdx := IselTG(helios_ir.Gpr.Rdx)
    var w := List[helios_ir.Location].New(a)
    match op {
        .Mul64Wide | .Imul64Wide {
            try IselTPush(mut w, [rax, u, rdx, rax][..])
        }
        .Cdq | .Cqo {
            try IselTPush(mut w, [rax, rdx][..])
        }
        .Idiv32 | .Div32 | .Idiv64 | .Div64 {
            try IselTPush(mut w, [rax, rdx, u, rax, rdx][..])
        }
        .Cmp32M | .Cmp64M {
            try IselTPush(mut w, [u, base][..])
        }
        .Xchg32 | .Xchg64 | .LockXadd32 | .LockXadd64 {
            try IselTPush(mut w, [d, u, base][..])
        }
        .LockCmpxchg32 | .LockCmpxchg64 {
            try IselTPush(mut w, [rax, rax, u, base][..])
        }
        .Pblendvb | .VPblendvb {
            try IselTPush(mut w, [d, u, u2, IselTX(0)][..])
        }
        _ {
            // The shifts by cl: def, value, count in rcx.
            try IselTPush(mut w, [d, u, IselTG(helios_ir.Gpr.Rcx)][..])
        }
    }
    return w.Done()[..]
}

// Every straight-line row in MopTable has an encoder form (including Pmulld, Packusdw, VPmulld, VPackusdw).
IselTNoForm(op: MopX64): bool {
    _ = op
    return false
}

test "isel_enc R6: every straight-line row encodes under v3; branches, calls and macros are refused" (sys: &System) {
    a := sys.arena
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    v := try f.AddVreg(helios_ir.Rep.Word64, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    var encoded := 0
    for t in 0..MopCount {
        info := MopTable[t]
        i := try f.AddInst(u16(info.op), 0, 0, helios_ir.RegSet.None())
        locs := try IselTSample(a, &info)
        for k, l in locs.Items() {
            try IselTOp(mut f, v, k == 0 && info.shape != MopShape.U && info.shape != MopShape.UU && info.shape != MopShape.UA && info.shape != MopShape.UX, l)
        }
        var e := masm_x64.Enc.NewFor(a, cpu.FeatureSet.V3)
        var ok := true
        IselEncode(mut e, &f, i) else { ok = false }
        straight := !(info.terminator || info.call || info.macro)
        if straight && !IselTNoForm(info.op) {
            if !ok || e.Failure() != masm_x64.Fault.None || (info.op != MopX64.Nop && e.Offset() == 0) {
                sys.PrintErr("isel_enc: row {n} did not encode\n", (n: info.name)) else {}
                Assert(false)
            }
            encoded += 1
        } else {
            Assert(!ok || e.Failure() != masm_x64.Fault.None)
        }
    }
    Assert(encoded > 200)
}

test "isel_enc R6: the baseline refuses a v3 row with NoFeature, never a panic" (sys: &System) {
    a := sys.arena
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    v := try f.AddVreg(helios_ir.Rep.Word64, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    i := try f.AddInst(u16(MopX64.Shlx32), 0, 0, helios_ir.RegSet.None())
    try IselTOp(mut f, v, true, IselTG(helios_ir.Gpr.Rax))
    try IselTOp(mut f, v, false, IselTG(helios_ir.Gpr.Rcx))
    try IselTOp(mut f, v, false, IselTG(helios_ir.Gpr.Rdx))
    var e := masm_x64.Enc.New(a)
    try IselEncode(mut e, &f, i)
    Assert(e.Failure() == masm_x64.Fault.NoFeature)
    Assert(e.Offset() == 0)
}

// One move of representation `rep`.
IselTMove(src: helios_ir.Location, dst: helios_ir.Location, rep: helios_ir.Rep): helios_ir.MachMove {
    return helios_ir.MachMove(src: src, dst: dst, rep: rep)
}

test "isel_enc rematerializes high-bit constants and preserves sign-extended imm32 loads" (sys: &System) {
    a := sys.arena
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    tagged := helios_ir.Location.OfConst(try f.AddConst(word.BoxInt32(36), helios_ir.Rep.Tagged))
    small := helios_ir.Location.OfConst(try f.AddConst(0xFFFF_FFFF_8000_0000, helios_ir.Rep.Word64))
    unsigned := helios_ir.Location.OfConst(try f.AddConst(0x0000_0000_FFFF_FFFF, helios_ir.Rep.Word64))
    dbl := helios_ir.Location.OfConst(try f.AddConst(word.Box(-1.0), helios_ir.Rep.Float64))
    rax := IselTG(helios_ir.Gpr.Rax)
    slot := helios_ir.Location.InSlot(-4)
    var e := masm_x64.Enc.New(a)
    for m in [
        IselTMove(tagged, rax, helios_ir.Rep.Tagged), IselTMove(tagged, slot, helios_ir.Rep.Tagged),
        IselTMove(small, rax, helios_ir.Rep.Word64), IselTMove(small, slot, helios_ir.Rep.Word64),
        IselTMove(unsigned, rax, helios_ir.Rep.Word64), IselTMove(unsigned, slot, helios_ir.Rep.Word64),
        IselTMove(dbl, IselTX(1), helios_ir.Rep.Float64),
    ] {
        try IselEncMove(mut e, &f, m)
    }
    Assert(e.Failure() == masm_x64.Fault.None)
    want := [
        "movabs\trax, -0x6ffffffffffdc", "movabs\tr11, -0x6ffffffffffdc", "mov\tqword ptr [rbp - 0x20], r11",
        "mov\trax, -0x80000000", "mov\tqword ptr [rbp - 0x20], -0x80000000",
        "mov\teax, 0xffffffff", "mov\tr11d, 0xffffffff", "mov\tqword ptr [rbp - 0x20], r11",
        "movabs\tr11, -0x4010000000000000", "movq\txmm1, r11",
    ]
    Assert(IselTDisasmMatches(sys, e.Bytes(), want[..]))
}

test "isel_enc R6: the resolver's moves encode: a swap of two spilled values goes through xmm15 while r11 holds the cycle" (sys: &System) {
    a := sys.arena
    f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    s4 := helios_ir.Location.InSlot(-4)
    s5 := helios_ir.Location.InSlot(-5)
    swap := [IselTMove(s4, s5, helios_ir.Rep.Tagged), IselTMove(s5, s4, helios_ir.Rep.Tagged)]
    var r := helios.PmoveResolver.New(a)
    var seq := List[helios_ir.MachMove].New(a)
    try r.Resolve(swap[..], mut seq)
    var e := masm_x64.Enc.New(a)
    for m in seq.Items() {
        try IselEncMove(mut e, &f, m)
    }
    Assert(e.Failure() == masm_x64.Fault.None)
    want := ["mov\tr11, qword ptr [rbp - 0x28]", "movsd\txmm15, qword ptr [rbp - 0x20]", "movsd\tqword ptr [rbp - 0x28], xmm15", "mov\tqword ptr [rbp - 0x20], r11"]
    Assert(IselTDisasmMatches(sys, e.Bytes(), want[..]))
}

test "isel_enc R6: no operand or move names a pinned register, and a vector move is refused (O2's), never a panic" (sys: &System) {
    a := sys.arena
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    v := try f.AddVreg(helios_ir.Rep.Word64, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    // A def in r14 (the cage base) and a use of r15 (cx) as a value.
    def14 := try f.AddInst(u16(MopX64.Add64), 0, 0, helios_ir.RegSet.None())
    try IselTOp(mut f, v, true, IselTG(helios_ir.Gpr.R14))
    try IselTOp(mut f, v, false, IselTG(helios_ir.Gpr.Rcx))
    try IselTOp(mut f, v, false, IselTG(helios_ir.Gpr.Rdx))
    use15 := try f.AddInst(u16(MopX64.LoadCage64), 0x10, 0, helios_ir.RegSet.None())
    try IselTOp(mut f, v, true, IselTG(helios_ir.Gpr.Rax))
    try IselTOp(mut f, v, false, IselTG(helios_ir.Gpr.R15))
    for i in [def14, use15] {
        var e := masm_x64.Enc.New(a)
        var failed := false
        IselEncode(mut e, &f, i) else { failed = true }
        Assert(failed && e.Offset() == 0)
    }
    rax := IselTG(helios_ir.Gpr.Rax)
    // Register-to-register Rep.Vec moves encode cleanly under both Baseline and V3.
    var ev := masm_x64.Enc.NewFor(a, cpu.FeatureSet.V3)
    try IselEncMove(mut ev, &f, IselTMove(IselTX(1), IselTX(2), helios_ir.Rep.Vec))
    Assert(ev.Failure() == masm_x64.Fault.None && ev.Offset() > 0)
    bad := [
        IselTMove(rax, IselTG(helios_ir.Gpr.Rbp), helios_ir.Rep.Word64),
        IselTMove(IselTG(helios_ir.Gpr.Rsp), rax, helios_ir.Rep.Word64),
        IselTMove(helios_ir.Location.InSlot(-4), IselTX(2), helios_ir.Rep.Vec),
        // A general value between a general and an XMM register is no move the resolver makes.
        IselTMove(rax, IselTX(2), helios_ir.Rep.Word64),
    ]
    for m in bad {
        var e := masm_x64.Enc.New(a)
        var failed := false
        IselEncMove(mut e, &f, m) else { failed = true }
        Assert(failed && e.Offset() == 0)
    }
}

test "isel_enc R6: an int32-to-double conversion zeroes its destination first (no false dependency), both modes" (sys: &System) {
    a := sys.arena
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    x := try f.AddVreg(helios_ir.Rep.Float64, helios_ir.NoNode)
    n := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    i := try f.AddInst(u16(MopX64.Cvtsi2sd32), 0, 0, helios_ir.RegSet.None())
    try IselTOp(mut f, x, true, IselTX(1))
    try IselTOp(mut f, n, false, IselTG(helios_ir.Gpr.Rcx))
    var code := List[u8].New(a)
    for set in [cpu.FeatureSet.Baseline, cpu.FeatureSet.V3] {
        var e := masm_x64.Enc.NewFor(a, set)
        try IselEncode(mut e, &f, i)
        Assert(e.Failure() == masm_x64.Fault.None)
        for b in e.Bytes() {
            try code.Push(b)
        }
    }
    want := ["xorps\txmm1, xmm1", "cvtsi2sd\txmm1, ecx", "vxorps\txmm1, xmm1, xmm1", "vcvtsi2sd\txmm1, xmm1, ecx"]
    Assert(IselTDisasmMatches(sys, code.Items(), want[..]))
}

test "isel_enc rejects a prep copy over an atomic address and a non-RAX cmpxchg, before emitting" (sys: &System) {
    a := sys.arena
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    v := try f.AddVreg(helios_ir.Rep.Word64, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    rax := IselTG(helios_ir.Gpr.Rax)
    rdx := IselTG(helios_ir.Gpr.Rdx)
    rcx := IselTG(helios_ir.Gpr.Rcx)
    for op in [MopX64.Xchg64, MopX64.LockXadd64, MopX64.LockCmpxchg64] {
        i := try f.AddInst(u16(op), 0, 0, helios_ir.RegSet.None())
        try IselTOp(mut f, v, true, rdx)
        try IselTOp(mut f, v, false, rax)
        if op == MopX64.LockCmpxchg64 {
            try IselTOp(mut f, v, false, rcx)
        }
        try IselTOp(mut f, v, false, rdx)
        var e := masm_x64.Enc.New(a)
        var refused := false
        IselEncode(mut e, &f, i) else { refused = true }
        Assert(refused && e.Offset() == 0)
    }
}
