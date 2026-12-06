// Why: verifies diagnostic fold emission, strict shape/safety validation, and rejection
// of non-canonical or reference-bearing return constants.
// What: 4 unit tests covering EmitFoldWitness disassembly, invalid-shape rejection,
// foreign-allocation checks, and canonical non-reference scalar filtering.
// How: feeds synthetic MachFunc/MachAlloc inputs into EmitFoldWitness and checks errors
// and llvm-objdump listings.

import helios_ir
import layout
import oct_heap.word

const EmitTestBits: u64 = 0xFFF9_0000_0000_0024

enum EmitTestCase {
    Mov
    Remat
    Shim
    Guard
    Poll
    Condition
    WrongTarget
    WrongReturn
    WrongUsePosition
    WrongDefPosition
    WrongAlloc
    FrameState
    WrongConstant
    Safepoint
    StackMap
    Spill
    LateMove
    EdgeMove
}

EmitTestSelect(a: &Arena, seed: EmitTestCase, kbits: u64): layout.CompileError!IselOut from a {
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    v := try f.AddVreg(helios_ir.Rep.Tagged, helios_ir.NoNode)
    k := try f.AddConst(kbits, helios_ir.Rep.Tagged)
    try f.SetVregConst(v, k)
    rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
    result := if seed == EmitTestCase.WrongReturn { helios_ir.Location.InGpr(helios_ir.Gpr.Rdx) } else { rax }
    none_regs := helios_ir.RegSet.None()
    _ = try f.StartBlock(0)
    jump := if seed == EmitTestCase.Condition { MopX64.Jcc } else { MopX64.Jmp }
    _ = try f.AddInst(u16(jump), 0, helios_ir.InstTerminator, none_regs)
    args: [0]helios_ir.Vreg = []
    _ = try f.AddSucc(if seed == EmitTestCase.WrongTarget { 0 } else { 1 }, args[..])
    _ = try f.StartBlock(1)
    if seed != EmitTestCase.Remat {
        op := match seed {
            .Shim { MopX64.CallShim }
            .Guard { MopX64.ExitIf }
            .Poll { MopX64.Poll }
            _ { MopX64.Mov64I }
        }
        // Even a missing effect bit cannot cause an unsupported row to be encoded.
        bits := if seed == EmitTestCase.WrongConstant { kbits + 1 } else { kbits }
        flags := if seed == EmitTestCase.Safepoint { helios_ir.InstSafepoint } else { 0 }
        mov := try f.AddInst(u16(op), bits, flags, none_regs)
        if seed == EmitTestCase.WrongDefPosition {
            try f.AddOperand(helios_ir.MachOperand(vreg: v, kind: helios_ir.OperandKind.Def, pos: helios_ir.OperandPos.Early,
                constraint: helios_ir.Constraint.Fixed, aux: 0, loc: rax))
        } else {
            try f.DefFixed(v, rax)
        }
        if seed == EmitTestCase.FrameState {
            try f.SetInstState(mov, 0)
        }
    }
    ret := try f.AddInst(u16(MopX64.Return), 0, helios_ir.InstTerminator, none_regs)
    if seed == EmitTestCase.WrongUsePosition {
        try f.AddOperand(helios_ir.MachOperand(vreg: v, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Late,
            constraint: helios_ir.Constraint.Fixed, aux: 0, loc: result))
    } else {
        try f.UseFixed(v, result)
    }
    try f.Finish(a)
    var al := try helios_ir.MachAllocBuild.New(a, &f)
    alloc_ret := if seed == EmitTestCase.WrongAlloc { helios_ir.Location.InGpr(helios_ir.Gpr.Rdx) } else { result }
    try al.SetOperandLoc(&f, ret, 0, alloc_ret)
    if seed == EmitTestCase.Remat {
        try al.AddMove(helios_ir.PointBefore(ret), helios_ir.MachMove(src: helios_ir.Location.OfConst(k), dst: rax, rep: helios_ir.Rep.Tagged))
    } else {
        try al.SetOperandLoc(&f, 1, 0, rax)
    }
    if seed == EmitTestCase.StackMap {
        slots: [0]helios_ir.MachMapSlot = []
        try al.AddStackMap(1, slots[..])
    }
    if seed == EmitTestCase.Spill {
        al.SetFrameSlots(1)
    }
    if seed == EmitTestCase.LateMove {
        try al.AddMove(helios_ir.PointAfter(ret), helios_ir.MachMove(src: helios_ir.Location.OfConst(k), dst: rax, rep: helios_ir.Rep.Tagged))
    }
    if seed == EmitTestCase.EdgeMove {
        try al.AddEdgeMove(0, helios_ir.MachMove(src: helios_ir.Location.OfConst(k), dst: rax, rep: helios_ir.Rep.Tagged))
    }
    return IselOut(func: f, alloc: try al.Finish(a))
}

EmitTestBranch(a: &Arena, mnemonic: str, to: int): OutOfMemory!str from a {
    return try a.Fmt("{mnemonic}\t0x{to:x} <.text+0x{to:x}>", (mnemonic, to))
}

test "HX20 staged emission: selected jump and tagged return with J16 frame and noncollecting tails (llvm-objdump)" (sys: &System) {
    a := sys.arena
    for seed in [EmitTestCase.Mov, EmitTestCase.Remat] {
        sel := try EmitTestSelect(a, seed, EmitTestBits)
        w := try EmitFoldWitness(&sel.func, &sel.alloc, 5, a)
        bs := w.bytes
        Assert(bs.Len() > w.epilogue && w.entry_jump >= 9 && w.body == w.entry_jump + 2 && w.return_jump == w.body + 10 && w.epilogue == w.return_jump + 2)
        // Standard Helios prologue: push rbp, set rbp, then push imm32 descriptor with bit 31 clear.
        Assert(bs[0] == 0x55 && bs[1] == 0x48 && bs[2] == 0x89 && bs[3] == 0xE5 && bs[4] == 0x68)
        Assert(bs[5] == 5 && bs[6] == 0 && bs[7] == 0 && bs[8] == u8(layout.FrameKindHelios << 4))
        Assert(bs[w.entry_jump] == 0xEB && bs[w.entry_jump + 1] == 0)
        Assert(bs[w.return_jump] == 0xEB && bs[w.return_jump + 1] == 0)
        limit := w.epilogue + 10
        depth := limit + 13
        want := [
            "push\trbp", "mov\trbp, rsp", "push\t0x20000005",
            "lea\trax, [rsp - 0x18]", "cmp\trax, qword ptr [r15 - 0x10]", try EmitTestBranch(a, "jb", limit),
            "sub\trsp, 0x18", "mov\teax, dword ptr [r15 + 0x20]", "inc\teax", "mov\tdword ptr [r15 + 0x20], eax",
            "cmp\teax, dword ptr [r15 + 0x24]", try EmitTestBranch(a, "ja", depth),
            "mov\trax, rbx", "sub\trax, qword ptr [r15 + 0x28]", "mov\tqword ptr [rbp - 0x10], rax",
            "mov\trax, qword ptr [rbx + 0x28]", "mov\tqword ptr [rbp - 0x18], rax", try EmitTestBranch(a, "jmp", w.body),
            "movabs\trax, -0x6ffffffffffdc", try EmitTestBranch(a, "jmp", w.epilogue),
            "dec\tdword ptr [r15 + 0x20]", "lea\trsp, [rbp]", "pop\trbp", "ret",
            "mov\trax, -0x1", "lea\trsp, [rbp]", "pop\trbp", "ret",
            "mov\trax, -0x1", "dec\tdword ptr [r15 + 0x20]", "lea\trsp, [rbp]", "pop\trbp", "ret",
        ]
        Assert(IselTDisasmMatches(sys, bs, want[..]))
    }
}

test "HX20 staged emission refuses unproved routes before encoding" (sys: &System) {
    a := sys.arena
    for seed in [
        EmitTestCase.Shim, EmitTestCase.Guard, EmitTestCase.Poll, EmitTestCase.Condition, EmitTestCase.WrongTarget,
        EmitTestCase.WrongReturn, EmitTestCase.WrongUsePosition, EmitTestCase.WrongDefPosition, EmitTestCase.WrongAlloc,
        EmitTestCase.WrongConstant, EmitTestCase.FrameState, EmitTestCase.Safepoint, EmitTestCase.StackMap,
        EmitTestCase.Spill, EmitTestCase.LateMove, EmitTestCase.EdgeMove,
    ] {
        sel := try EmitTestSelect(a, seed, EmitTestBits)
        Assert(EmitTestRejected(a, &sel.func, &sel.alloc, 5))
    }
    sel := try EmitTestSelect(a, EmitTestCase.Mov, EmitTestBits)
    Assert(EmitTestRejected(a, &sel.func, &sel.alloc, layout.DescriptorIndexMask + 1))
}

EmitTestRejected(a: &Arena, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, index: u32): bool {
    return match EmitFoldWitness(f, al, index, a) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Internal }
    }
}

test "HX20 staged emission refuses a foreign allocation before indexing it" (sys: &System) {
    a := sys.arena
    sel := try EmitTestSelect(a, EmitTestCase.Mov, EmitTestBits)
    var other := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    try other.Finish(a)
    build := try helios_ir.MachAllocBuild.New(a, &other)
    empty := try build.Finish(a)
    Assert(EmitTestRejected(a, &sel.func, &empty, 5))
}

test "HX20 staged emission accepts only canonical, non-reference JavaScript scalar returns" (sys: &System) {
    a := sys.arena
    obj := word.EncodeObject(1) else { fail layout.CompileError.Internal() }
    for seed in [EmitTestCase.Mov, EmitTestCase.Remat] {
        for w in [word.Term, word.Exc, word.Hole, word.ArgumentsMarker + 1, obj, 0xFFF9_0001_0000_0000, 0x7FF8_0000_0000_0001] {
            sel := try EmitTestSelect(a, seed, w)
            Assert(EmitTestRejected(a, &sel.func, &sel.alloc, 5))
        }
        for w in [word.Undefined, word.Null, word.True, word.False, word.CanonicalNaN, word.CanonicalPosNaN, 0x8000_0000_0000_0000] {
            sel := try EmitTestSelect(a, seed, w)
            witness := try EmitFoldWitness(&sel.func, &sel.alloc, 5, a)
            at := witness.body
            Assert(witness.return_jump == at + 10 && witness.bytes[at] == 0x48 && witness.bytes[at + 1] == 0xB8)
            for i in 0..8 {
                Assert(witness.bytes[at + 2 + i] == Trunc[u8](w >> Trunc[u32](i * 8)))
            }
        }
    }
}
