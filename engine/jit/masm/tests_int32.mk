// Why: Verifies `Glint.AddInt32`, `SubInt32`, `AddInt32Imm`, `SubInt32Imm`, and `MulInt32` branch on exact 32-bit boundaries and `-0` products while selecting `imm8` when in range.
// What: `Case`, `Op`, `Exact`, `Emit`, `Check`, and boundary/encoding tests for register and immediate int32 arithmetic macros.
// How: Executes generated code on `Cpu` across edge values (`Min`, `Max`, `0`, `-1`, `-0` products) and inspects `llvm-objdump` output for `imm8` vs `imm32` encodings.

// One case: the operands as i32, and whether the overflow label must be taken.
type Case = (x: i32, y: i32, taken: bool)

// The macros under test.
enum Op: u8 {
    Add
    Sub
    Mul
    AddImm
    SubImm
}

// Exact is the mathematical result of op on x and y.
Exact(op: Op, x: i32, y: i32): i64 {
    return match op {
        .Add | .AddImm { i64(x) + i64(y) }
        .Sub | .SubImm { i64(x) - i64(y) }
        .Mul { i64(x) * i64(y) }
    }
}

// Emit emits op over eax and ecx (or y as a script constant) with its overflow label, then the fall-through marker,
// and finishes it.
Emit(a: &Arena, op: Op, y: i32): Failed!Glint from a {
    var g := Glint.New(a)
    ovf := g.NewLabel()
    match op {
        .Add { g.AddInt32(Gpr.Rax, Gpr.Rcx, ovf) }
        .Sub { g.SubInt32(Gpr.Rax, Gpr.Rcx, ovf) }
        .Mul { g.MulInt32(Gpr.Rax, Gpr.Rcx, Gpr.Rdx, ovf) }
        .AddImm { g.AddInt32Imm(Gpr.Rax, y, ovf) }
        .SubImm { g.SubInt32Imm(Gpr.Rax, y, ovf) }
    }
    g.Marked(ovf)
    try Fin(mut g)
    return g
}

// Check runs each case of op: true when the label is taken exactly when the case says, which must also be exactly
// when the result is not an int32 (outside its range, or a -0 product), and the fall-through eax is the result.
Check(a: &Arena, op: Op, cases: []Case): Failed!bool {
    for c in cases {
        g := try Emit(a, op, c.y)
        code := Code(&g)
        exact := Exact(op, c.x, c.y)
        negzero := op == Op.Mul && exact == 0 && (c.x < 0 || c.y < 0)
        if c.taken != (exact < -0x8000_0000 || exact > 0x7FFF_FFFF || negzero) {
            return false
        }
        x := u64(Trunc[u32](c.x))
        y := u64(Trunc[u32](c.y))
        m := Run(code, [(r: Gpr.Rax, v: x), (r: Gpr.Rcx, v: y)][..])
        ok := if c.taken { m.halt == Halt.End } else { m.halt == Halt.Trap && Reg(&m, Gpr.Rax) == u64(Trunc[u32](exact)) }
        if !ok {
            return false
        }
    }
    return true
}

// The int32 edges.
const Max: i32 = 0x7FFF_FFFF
const Min: i32 = -0x8000_0000

test "masm 3.1: add and sub take the overflow label exactly past int32's boundaries" (sys: &System) {
    a := sys.arena
    adds: [11]Case = [
        (x: Max, y: 1, taken: true), (x: Max - 1, y: 1, taken: false), (x: Max, y: 0, taken: false),
        (x: Min, y: -1, taken: true), (x: Min + 1, y: -1, taken: false), (x: Min, y: Max, taken: false),
        (x: Max, y: Max, taken: true), (x: Min, y: Min, taken: true), (x: -1, y: -1, taken: false),
        (x: 0x4000_0000, y: 0x4000_0000, taken: true), (x: 0x3FFF_FFFF, y: 0x4000_0000, taken: false),
    ]
    Assert(try Check(a, Op.Add, adds[..]))
    Assert(try Check(a, Op.AddImm, adds[..]))
    subs: [10]Case = [
        (x: Min, y: 1, taken: true), (x: Min + 1, y: 1, taken: false), (x: Max, y: -1, taken: true),
        (x: Max - 1, y: -1, taken: false), (x: 0, y: Min, taken: true), (x: -1, y: Min, taken: false),
        (x: Min, y: Min, taken: false), (x: Max, y: Min, taken: true), (x: Min, y: Max, taken: true),
        (x: 5, y: 1000, taken: false),
    ]
    Assert(try Check(a, Op.Sub, subs[..]))
    Assert(try Check(a, Op.SubImm, subs[..]))
}

test "masm 3.1: mul takes the overflow label exactly past int32's boundaries and on -0" (sys: &System) {
    a := sys.arena
    muls: [16]Case = [
        (x: 0x10000, y: 0x8000, taken: true), (x: -0x10000, y: 0x8000, taken: false),
        (x: 46341, y: 46341, taken: true), (x: 46340, y: 46340, taken: false),
        (x: Min, y: -1, taken: true), (x: Min, y: 1, taken: false), (x: Max, y: -1, taken: false),
        (x: Max, y: 2, taken: true), (x: -46341, y: 46341, taken: true), (x: -1, y: -1, taken: false),
        (x: 0, y: -5, taken: true), (x: -5, y: 0, taken: true), (x: 0, y: Min, taken: true),
        (x: 0, y: 5, taken: false), (x: 0, y: 0, taken: false), (x: 7, y: -6, taken: false),
    ]
    Assert(try Check(a, Op.Mul, muls[..]))
}

test "masm 3.3: a script constant of -128..127 takes the imm8 form, a wider one imm32" (sys: &System) {
    a := sys.arena
    var g := Glint.New(a)
    l := g.NewLabel()
    g.AddInt32Imm(Gpr.Rcx, 127, l)
    Assert(HasBytes(g.Bytes(), 0, b"\x83\xC1\x7F"))
    g = Glint.New(a)
    l2 := g.NewLabel()
    g.SubInt32Imm(Gpr.Rcx, 128, l2)
    Assert(HasBytes(g.Bytes(), 0, b"\x81\xE9\x80\x00\x00\x00"))
}
