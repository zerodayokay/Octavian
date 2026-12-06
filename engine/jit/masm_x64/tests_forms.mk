// Why: Defines the operand tables and form sweep emitters used by the integer disassembly and stub-mode test suites.
// What: `AllForms`, `Forms`, `AllWidths`, `SampleMems`, `RegAt`, `AluAt`, `Harness` integer sweep methods, and sample displacement/immediate/count tables.
// How: Enumerates every register, width, ALU/unary/shift/mov/extend/rmw form, and edge-case memory operand so tests cover all encoder paths uniformly.

const DispZero: i32 = 0
const DispWord: i32 = 8
const DispMax8: i32 = 127
const DispMin8: i32 = -128
const Disps: [9]i32 = [0, 1, -1, 127, -128, 128, -129, 0x7FFF_FFFF, -0x8000_0000]

// Sample immediates: the imm8 edges, the 8-bit and 16-bit unsigned edges and the imm32 edges.
const Imms: [13]i32 = [0, 1, -1, 127, -128, 128, -129, 255, 0x7FFF, -0x8000, 0xFFFF, 0x7FFF_FFFF, -0x8000_0000]

// Sample counts of the shifts and bt: 1 takes the short shift form.
const Counts: [7]u8 = [0, 1, 2, 5, 31, 63, 255]

const AllWidths: [4]Width = [Width.W8, Width.W16, Width.W32, Width.W64]
const ShiftOps: [5]ShiftOp = [ShiftOp.Rol, ShiftOp.Ror, ShiftOp.Shl, ShiftOp.Shr, ShiftOp.Sar]
const UnOps: [6]UnOp = [UnOp.Not, UnOp.Neg, UnOp.Mul, UnOp.Imul, UnOp.Div, UnOp.Idiv]

// RegAt is the register with hardware number i (0..15).
RegAt(i: int): Gpr {
    return Cast[Gpr](Trunc[u8](i))
}

// CondAt is the condition with number i (0..15).
CondAt(i: int): Cond {
    return Cast[Cond](Trunc[u8](i))
}

// AluAt is the ALU operation with number i (0..7).
AluAt(i: int): AluOp {
    return Cast[AluOp](Trunc[u8](i))
}

// ShiftName and UnName are the mnemonics of the shift and unary groups.
ShiftName(op: ShiftOp): str {
    return match op {
        .Rol { "rol" }
        .Ror { "ror" }
        .Shl { "shl" }
        .Shr { "shr" }
        .Sar { "sar" }
    }
}

UnName(op: UnOp): str {
    return match op {
        .Not { "not" }
        .Neg { "neg" }
        .Mul { "mul" }
        .Imul { "imul" }
        .Div { "div" }
        .Idiv { "idiv" }
    }
}

ScanName(op: ScanOp): str {
    return if op == ScanOp.Bsf { "bsf" } else { "bsr" }
}

StepName(op: StepOp): str {
    return if op == StepOp.Inc { "inc" } else { "dec" }
}

// Wide is true for W16, W32 and W64.
Wide(w: Width): bool {
    return w != Width.W8
}

// ExtOk is true when movzx and movsx take source width sw to destination width w.
ExtOk(w: Width, sw: Width): bool {
    return u8(sw) <= u8(Width.W16) && u8(w) > u8(sw)
}

// AluImm is how LLVM prints an ALU or imul immediate: the sign-extended imm8 form, which an immediate takes when
// its value as the width sees it is -128..127 (W8 has none), prints signed.
AluImm(w: Width, imm: i32): i64 {
    v := if w == Width.W16 { i64(Trunc[i16](imm)) } else { i64(imm) }
    return if w != Width.W8 && v >= -128 && v <= 127 { v } else { FullImm(w, imm) }
}

// A register, register form: `mn x, y` at width w.
enum RRForm {
    Mov
    Alu(op: AluOp)
    Test
    Xchg
    Imul
    Bt
    Scan(op: ScanOp)
    Cmov(cc: Cond)
    Movzx(sw: Width)
    Movsx(sw: Width)
    Movsxd
}

RRForm.WidthOk(&self, w: Width): bool {
    return match self {
        .Mov | .Alu(op: _) | .Test | .Xchg { true }
        .Imul | .Bt | .Scan(op: _) | .Cmov(cc: _) { Wide(w) }
        .Movzx(sw) { ExtOk(w, *sw) }
        .Movsx(sw) { ExtOk(w, *sw) }
        .Movsxd { w == Width.W64 }
    }
}

RRForm.Emit(&self, e: mut Enc, w: Width, x: Gpr, y: Gpr) {
    match self {
        .Mov { e.MovRR(w, x, y) }
        .Alu(op) { e.AluRR(*op, w, x, y) }
        .Test { e.TestRR(w, x, y) }
        .Xchg { e.XchgRR(w, x, y) }
        .Imul { e.ImulRR(w, x, y) }
        .Bt { e.BtRR(w, x, y) }
        .Scan(op) { e.ScanRR(*op, w, x, y) }
        .Cmov(cc) { e.CmovRR(*cc, w, x, y) }
        .Movzx(sw) { e.MovzxRR(w, x, *sw, y) }
        .Movsx(sw) { e.MovsxRR(w, x, *sw, y) }
        .Movsxd { e.MovsxdRR(x, y) }
    }
}

RRForm.Text(&self, l: mut Listing, w: Width, x: Gpr, y: Gpr): OutOfMemory!void {
    // The second operand's width, and whether LLVM prints the operands in xchg's order.
    var yw := w
    var swap := false
    match self {
        .Mov { try l.Mn("mov") }
        .Alu(op) { try l.Mn(AluNames[Cast[int](u8(*op))]) }
        .Test { try l.Mn("test") }
        .Xchg {
            try l.Mn("xchg")
            swap = true
        }
        .Imul { try l.Mn("imul") }
        .Bt { try l.Mn("bt") }
        .Scan(op) { try l.Mn(ScanName(*op)) }
        .Cmov(cc) { try l.Mn2("cmov", *cc) }
        .Movzx(sw) {
            try l.Mn("movzx")
            yw = *sw
        }
        .Movsx(sw) {
            try l.Mn("movsx")
            yw = *sw
        }
        .Movsxd {
            try l.Mn("movsxd")
            yw = Width.W32
        }
    }
    if swap {
        // LLVM prints xchg's ModRM.reg (y) first, and rax first in its one-byte form with rax (90+r).
        short := w != Width.W8 && x != y && (x == Gpr.Rax || y == Gpr.Rax)
        try l.Reg(w, if short { Gpr.Rax } else { y })
        try l.Reg(w, if short && x == Gpr.Rax { y } else { x })
    } else {
        try l.Reg(w, x)
        try l.Reg(yw, y)
    }
    try l.End()
}

// A register, memory form: `mn x, [m]`, a load.
enum RMForm {
    Mov
    Alu(op: AluOp)
    Imul
    Scan(op: ScanOp)
    Cmov(cc: Cond)
    Lea
    Movzx(sw: Width)
    Movsx(sw: Width)
    Movsxd
}

RMForm.WidthOk(&self, w: Width): bool {
    return match self {
        .Mov | .Alu(op: _) { true }
        .Imul | .Scan(op: _) | .Cmov(cc: _) | .Lea { Wide(w) }
        .Movzx(sw) { ExtOk(w, *sw) }
        .Movsx(sw) { ExtOk(w, *sw) }
        .Movsxd { w == Width.W64 }
    }
}

RMForm.Emit(&self, e: mut Enc, w: Width, x: Gpr, m: Mem) {
    match self {
        .Mov { e.MovRM(w, x, m) }
        .Alu(op) { e.AluRM(*op, w, x, m) }
        .Imul { e.ImulRM(w, x, m) }
        .Scan(op) { e.ScanRM(*op, w, x, m) }
        .Cmov(cc) { e.CmovRM(*cc, w, x, m) }
        .Lea { e.Lea(w, x, m) }
        .Movzx(sw) { e.MovzxRM(w, x, *sw, m) }
        .Movsx(sw) { e.MovsxRM(w, x, *sw, m) }
        .Movsxd { e.MovsxdRM(x, m) }
    }
}

RMForm.Text(&self, l: mut Listing, w: Width, x: Gpr, m: &Mem): OutOfMemory!void {
    var mw := w
    var sized := true
    match self {
        .Mov { try l.Mn("mov") }
        .Alu(op) { try l.Mn(AluNames[Cast[int](u8(*op))]) }
        .Imul { try l.Mn("imul") }
        .Scan(op) { try l.Mn(ScanName(*op)) }
        .Cmov(cc) { try l.Mn2("cmov", *cc) }
        .Lea {
            try l.Mn("lea")
            sized = false
        }
        .Movzx(sw) {
            try l.Mn("movzx")
            mw = *sw
        }
        .Movsx(sw) {
            try l.Mn("movsx")
            mw = *sw
        }
        .Movsxd {
            try l.Mn("movsxd")
            mw = Width.W32
        }
    }
    try l.Reg(w, x)
    try l.Mem(sized, mw, m)
    try l.End()
}

// A memory, register form: `mn [m], x`; Cmpxchg and Xadd are emitted locked.
enum MRForm {
    Mov
    Alu(op: AluOp)
    Test
    Xchg
    Cmpxchg
    Xadd
}

MRForm.WidthOk(&self, w: Width): bool {
    return true
}

MRForm.Emit(&self, e: mut Enc, w: Width, m: Mem, x: Gpr) {
    match self {
        .Mov { e.MovMR(w, m, x) }
        .Alu(op) { e.AluMR(*op, w, m, x) }
        .Test { e.TestMR(w, m, x) }
        .Xchg { e.XchgMR(w, m, x) }
        .Cmpxchg {
            e.Lock()
            e.CmpxchgMR(w, m, x)
        }
        .Xadd {
            e.Lock()
            e.XaddMR(w, m, x)
        }
    }
}

MRForm.Text(&self, l: mut Listing, w: Width, m: &Mem, x: Gpr): OutOfMemory!void {
    match self {
        .Mov { try l.Mn("mov") }
        .Alu(op) { try l.Mn(AluNames[Cast[int](u8(*op))]) }
        .Test { try l.Mn("test") }
        .Xchg { try l.Mn("xchg") }
        .Cmpxchg {
            try l.Line("lock")
            try l.Mn("cmpxchg")
        }
        .Xadd {
            try l.Line("lock")
            try l.Mn("xadd")
        }
    }
    try l.Mem(true, w, m)
    try l.Reg(w, x)
    try l.End()
}

// An immediate form on a register or a memory operand: `mn x, imm`. Shift and Bt take a count; Imul is the
// three-operand form with its other register.
enum IForm {
    Mov
    Alu(op: AluOp)
    Test
    Shift(op: ShiftOp)
    Bt
    Imul(other: Gpr)
}

IForm.WidthOk(&self, w: Width): bool {
    return match self {
        .Bt | .Imul(other: _) { Wide(w) }
        _ { true }
    }
}

// IForm.TakesCount is true for the forms whose immediate is a u8 count.
IForm.TakesCount(&self): bool {
    return match self {
        .Shift(op: _) | .Bt { true }
        _ { false }
    }
}

IForm.EmitR(&self, e: mut Enc, w: Width, x: Gpr, imm: i32) {
    match self {
        .Mov { e.MovRI(w, x, imm) }
        .Alu(op) { e.AluRI(*op, w, x, imm) }
        .Test { e.TestRI(w, x, imm) }
        .Shift(op) { e.ShiftRI(*op, w, x, Trunc[u8](imm)) }
        .Bt { e.BtRI(w, x, Trunc[u8](imm)) }
        .Imul(other) { e.ImulRRI(w, x, *other, imm) }
    }
}

IForm.EmitM(&self, e: mut Enc, w: Width, m: Mem, imm: i32) {
    match self {
        .Mov { e.MovMI(w, m, imm) }
        .Alu(op) { e.AluMI(*op, w, m, imm) }
        .Test { e.TestMI(w, m, imm) }
        .Shift(op) { e.ShiftMI(*op, w, m, Trunc[u8](imm)) }
        .Bt { e.BtMI(w, m, Trunc[u8](imm)) }
        .Imul(other) { e.ImulRMI(w, *other, m, imm) }
    }
}

// IForm.Head writes the mnemonic; for Imul, its destination register first.
IForm.Head(&self, l: mut Listing, w: Width): OutOfMemory!void {
    match self {
        .Mov { try l.Mn("mov") }
        .Alu(op) { try l.Mn(AluNames[Cast[int](u8(*op))]) }
        .Test { try l.Mn("test") }
        .Shift(op) { try l.Mn(ShiftName(*op)) }
        .Bt { try l.Mn("bt") }
        .Imul(other: _) { try l.Mn("imul") }
    }
}

// IForm.Tail writes the immediate as LLVM prints it for this form, and ends the line; a shift by 1 has none.
IForm.Tail(&self, l: mut Listing, w: Width, imm: i32): OutOfMemory!void {
    match self {
        .Mov | .Test { try l.Imm(FullImm(w, imm)) }
        .Alu(op: _) | .Imul(other: _) { try l.Imm(AluImm(w, imm)) }
        .Shift(op: _) {
            if imm != 1 {
                try l.Imm(i64(Trunc[u8](imm)))
            }
        }
        .Bt { try l.Imm(i64(Trunc[u8](imm))) }
    }
    try l.End()
}

IForm.TextR(&self, l: mut Listing, w: Width, x: Gpr, imm: i32): OutOfMemory!void {
    try self.Head(l, w)
    try l.Reg(w, x)
    if other := self.Other() {
        try l.Reg(w, other)
    }
    try self.Tail(l, w, imm)
}

IForm.TextM(&self, l: mut Listing, w: Width, m: &Mem, imm: i32): OutOfMemory!void {
    try self.Head(l, w)
    if other := self.Other() {
        try l.Reg(w, other)
    }
    try l.Mem(true, w, m)
    try self.Tail(l, w, imm)
}

// IForm.Other is Imul's other register.
IForm.Other(&self): ?Gpr {
    return match self {
        .Imul(other) { some(*other) }
        _ { none }
    }
}

// A one-operand form on a register or a memory operand: `mn x`. Setcc is W8 only, Bswap W32 and W64 and only on a
// register; Push, Pop, Jmp and Call are 64-bit.
enum OneForm {
    Unary(op: UnOp)
    Step(op: StepOp)
    ShiftCl(op: ShiftOp)
    Setcc(cc: Cond)
    Bswap
    Push
    Pop
    Jmp
    Call
}

OneForm.WidthOk(&self, w: Width, on_mem: bool): bool {
    return match self {
        .Unary(op: _) | .Step(op: _) | .ShiftCl(op: _) { true }
        .Setcc(cc: _) { w == Width.W8 }
        .Bswap { !on_mem && u8(w) >= u8(Width.W32) }
        .Push | .Pop | .Jmp | .Call { w == Width.W64 }
    }
}

OneForm.EmitR(&self, s: mut Asm, w: Width, x: Gpr) {
    match self {
        .Unary(op) { s.enc.UnaryR(*op, w, x) }
        .Step(op) { s.enc.StepR(*op, w, x) }
        .ShiftCl(op) { s.enc.ShiftRCl(*op, w, x) }
        .Setcc(cc) { s.enc.SetccR(*cc, x) }
        .Bswap { s.enc.Bswap(w, x) }
        .Push { s.enc.PushR(x) }
        .Pop { s.enc.PopR(x) }
        .Jmp { s.enc.JmpR(x) }
        .Call { s.CallR(x) }
    }
}

OneForm.EmitM(&self, s: mut Asm, w: Width, m: Mem) {
    match self {
        .Unary(op) { s.enc.UnaryM(*op, w, m) }
        .Step(op) { s.enc.StepM(*op, w, m) }
        .ShiftCl(op) { s.enc.ShiftMCl(*op, w, m) }
        .Setcc(cc) { s.enc.SetccM(*cc, m) }
        .Bswap { s.enc.Fail(Fault.BadForm) }
        .Push { s.enc.PushM(m) }
        .Pop { s.enc.PopM(m) }
        .Jmp { s.enc.JmpM(m) }
        .Call { s.CallM(m) }
    }
}

OneForm.Head(&self, l: mut Listing): OutOfMemory!void {
    match self {
        .Unary(op) { try l.Mn(UnName(*op)) }
        .Step(op) { try l.Mn(StepName(*op)) }
        .ShiftCl(op) { try l.Mn(ShiftName(*op)) }
        .Setcc(cc) { try l.Mn2("set", *cc) }
        .Bswap { try l.Mn("bswap") }
        .Push { try l.Mn("push") }
        .Pop { try l.Mn("pop") }
        .Jmp { try l.Mn("jmp") }
        .Call { try l.Mn("call") }
    }
}

// OneForm.Tail ends the line: the shifts by cl name it.
OneForm.Tail(&self, l: mut Listing): OutOfMemory!void {
    if self.IsShiftCl() {
        try l.Reg(Width.W8, Gpr.Rcx)
    }
    try l.End()
}

OneForm.IsShiftCl(&self): bool {
    return match self {
        .ShiftCl(op: _) { true }
        _ { false }
    }
}

OneForm.TextR(&self, l: mut Listing, w: Width, x: Gpr): OutOfMemory!void {
    try self.Head(l)
    try l.Reg(w, x)
    try self.Tail(l)
}

OneForm.TextM(&self, l: mut Listing, w: Width, m: &Mem): OutOfMemory!void {
    try self.Head(l)
    try l.Mem(true, w, m)
    try self.Tail(l)
}

// Every form of every table: the harness sweeps them all, and the stub test runs each on the pinned registers.
view struct Forms {
    rr: List[RRForm]
    rm: List[RMForm]
    mr: List[MRForm]
    imm: List[IForm]
    one: List[OneForm]
}

// AllForms lists every form of every table.
AllForms(a: &Arena): OutOfMemory!Forms from a {
    var fs := Forms(
        rr: List[RRForm].New(a),
        rm: List[RMForm].New(a),
        mr: List[MRForm].New(a),
        imm: List[IForm].New(a),
        one: List[OneForm].New(a),
    )
    for k in 0..8 {
        try fs.rr.Push(RRForm.Alu(op: AluAt(k)))
        try fs.rm.Push(RMForm.Alu(op: AluAt(k)))
        try fs.mr.Push(MRForm.Alu(op: AluAt(k)))
        try fs.imm.Push(IForm.Alu(op: AluAt(k)))
    }
    for c in 0..16 {
        try fs.rr.Push(RRForm.Cmov(cc: CondAt(c)))
        try fs.rm.Push(RMForm.Cmov(cc: CondAt(c)))
        try fs.one.Push(OneForm.Setcc(cc: CondAt(c)))
    }
    for sw in [Width.W8, Width.W16] {
        try fs.rr.Push(RRForm.Movzx(sw: sw))
        try fs.rr.Push(RRForm.Movsx(sw: sw))
        try fs.rm.Push(RMForm.Movzx(sw: sw))
        try fs.rm.Push(RMForm.Movsx(sw: sw))
    }
    for op in [ScanOp.Bsf, ScanOp.Bsr] {
        try fs.rr.Push(RRForm.Scan(op: op))
        try fs.rm.Push(RMForm.Scan(op: op))
    }
    for op in ShiftOps {
        try fs.imm.Push(IForm.Shift(op: op))
        try fs.one.Push(OneForm.ShiftCl(op: op))
    }
    for op in UnOps {
        try fs.one.Push(OneForm.Unary(op: op))
    }
    for f in [RRForm.Mov, RRForm.Test, RRForm.Xchg, RRForm.Imul, RRForm.Bt, RRForm.Movsxd] {
        try fs.rr.Push(f)
    }
    for f in [RMForm.Mov, RMForm.Imul, RMForm.Lea, RMForm.Movsxd] {
        try fs.rm.Push(f)
    }
    for f in [MRForm.Mov, MRForm.Test, MRForm.Xchg, MRForm.Cmpxchg, MRForm.Xadd] {
        try fs.mr.Push(f)
    }
    for f in [IForm.Mov, IForm.Test, IForm.Bt, IForm.Imul(other: Gpr.Rsi), IForm.Imul(other: Gpr.R13)] {
        try fs.imm.Push(f)
    }
    for f in [OneForm.Step(op: StepOp.Inc), OneForm.Step(op: StepOp.Dec), OneForm.Bswap, OneForm.Push, OneForm.Pop, OneForm.Jmp, OneForm.Call] {
        try fs.one.Push(f)
    }
    return fs
}
