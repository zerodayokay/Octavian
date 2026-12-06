// Why: Verifies `Frame.DependencyTest` emits the exact three-instruction realm dependency check with an `Imm32CodeObject` relocation and preserves `rax` when using another scratch register.
// What: `DeptestCode`, `DeptestBuild`, and tests for `llvm-objdump`/`llvm-mc` disassembly, relocation site verification, `DepValid` fall-through vs `dep_slow` branching, and refusals.
// How: Builds a Helios frame containing `DependencyTest`, verifies fixed-width `cmp byte [s + disp32]` relocations, and runs `CallMach` across valid and non-valid dependency states.

import layout
import oct_object.protector
import masm_x64

// The realm record and its dependency table in the emulator's window.
const DeptestRealm: u64 = CallMemBase + 0x5000
const DeptestDeps: u64 = CallMemBase + 0x6000

// The code object whose byte the test reads.
const DeptestIndex: u32 = 9

// DeptestCode is a Helios frame's prologue, the test with scratch s, a fall-through marker and `dep_slow`: the code,
// the test's start and end, and dep_slow's offset.
struct DeptestCode {
    code: []u8
    from: int
    to: int
    slow: int
    relocs: []masm_x64.Reloc
}

DeptestBuild(a: &Arena, s: Gpr): OutOfMemory!DeptestCode from a {
    var code := masm_x64.Asm.New(a)
    var f := Frame.New(layout.FrameKindHelios)
    f.Prologue(mut code, DeptestIndex, CallFrameSize)
    slow := code.enc.NewLabel()
    from := code.enc.Offset()
    f.DependencyTest(mut code, DeptestIndex, s, slow)
    to := code.enc.Offset()
    code.enc.Ud2()
    code.enc.Bind(slow)
    code.enc.Ud2()
    f.Tail(mut code)
    code.enc.Finish() else {}
    at := code.enc.LabelOffset(slow) else { -1 }
    var rs := List[masm_x64.Reloc].New(a)
    for r in code.enc.Relocs() {
        try rs.Push(r)
    }
    return DeptestCode(code: try CallBytes(a, code.enc.Bytes()[0..code.enc.CodeLen()]), from: from, to: to, slow: at, relocs: rs.Done()[..])
}

test "masm 3.9: the dependency test decodes as 3.9's three instructions and its branch, the index an Imm32CodeObject site" (sys: &System) {
    a := sys.arena
    for s in [Gpr.Rax, Gpr.R11] {
        d := try DeptestBuild(a, s)
        name := if s == Gpr.Rax { "rax" } else { "r11" }
        var want := List[str].New(a)
        try want.Push(try a.Fmt("mov\t{name}, {m}", (name, m: try CallQword(a, "r15", layout.CxRealm))))
        try want.Push(try a.Fmt("mov\t{name}, {m}", (name, m: try CallQword(a, name, layout.RealmDepsBase))))
        cmp := try a.Fmt("cmp\tbyte ptr {m}, {v}", (m: try Disp(a, name, Cast[int](DeptestIndex)), v: try HexStr(a, i64(protector.DepValid))))
        try want.Push(cmp)
        try want.Push(try BranchText(a, "jne", d.slow - d.from))
        got := try CallListing(sys, d.code, d.from, d.to)
        if lines := got {
            Assert(SameListing(sys, lines.Items(), want.Items()))
        }
        // The loads are llvm-mc's shortest; the compare keeps its disp32 site (`80 /7 disp32 ib`).
        // cmp byte [s + disp32], imm8 is 7 bytes, 8 with r11's REX; the jne rel32 6.
        cmp_at := d.to - 6 - (if s == Gpr.Rax { 7 } else { 8 })
        Assert(try McSame(sys, d.code[d.from..cmp_at], want.Items()[0..2]))
        Assert(HasBytes(d.code, cmp_at, if s == Gpr.Rax { b"\x80\xB8" } else { b"\x41\x80\xBB" }))
        // The site: an Imm32CodeObject whose record holds the index, at the compare's disp32.
        var found := false
        for r in d.relocs {
            if r.kind == masm_x64.RelocKind.Imm32CodeObject && Cast[int](r.at) > d.from {
                Assert(r.arg == DeptestIndex && Cast[int](r.at) == d.to - 6 - 1 - 4)
                found = true
            }
        }
        Assert(found)
    }
}

test "masm 3.9: on the emulator the dependency test falls through on VALID and jumps to dep_slow otherwise, keeping rax" (sys: &System) {
    a := sys.arena
    for s in [Gpr.Rax, Gpr.R11] {
        d := try DeptestBuild(a, s)
        for byte in [Cast[u64](protector.DepValid), Cast[u64](protector.DepUnvalidated), 2] {
            var m := try CallMachNew(a)
            m.Put(CallCx + Cast[u64](layout.CxRealm), DeptestRealm)
            m.Put(DeptestRealm + Cast[u64](layout.RealmDepsBase), DeptestDeps)
            m.Store(DeptestDeps + Cast[u64](DeptestIndex), byte, 1)
            m.cpu.r[15] = CallCx
            m.cpu.r[0] = 42
            m.Run(d.code, d.from, d.slow)
            if byte == Cast[u64](protector.DepValid) {
                Assert(m.stop == CallStop.Cpu && m.cpu.halt == Halt.Trap)
            } else {
                Assert(m.stop == CallStop.Stop)
            }
            Assert((s == Gpr.Rax) || m.cpu.r[0] == 42)
        }
    }
    // A pinned scratch, or an index past 28 bits, is refused with nothing emitted.
    var code := masm_x64.Asm.New(a)
    var f := Frame.New(layout.FrameKindHelios)
    l := code.enc.NewLabel()
    f.DependencyTest(mut code, 1, Gpr.Rbx, l)
    Assert(code.enc.Failure() == Fault.PinnedWrite && code.enc.Offset() == 0)
    code = masm_x64.Asm.New(a)
    l2 := code.enc.NewLabel()
    f.DependencyTest(mut code, 0x1000_0000, Gpr.Rax, l2)
    Assert(code.enc.Failure() == Fault.BadForm && code.enc.Offset() == 0)
}
