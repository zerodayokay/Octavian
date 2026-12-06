// Why: Builds expected Intel-syntax `llvm-objdump` listings for integer forms (`Listing`).
// What: `Listing`, `NewListing`, `HexDigits`, `AluNames`, `FullImm`, `AluImm`, and operand/address formatting methods.
// How: Matches `llvm-objdump -M intel` formatting rules (tab separator, signed/unsigned immediate widths, hex suffixes, and base/index/scale/disp ordering).

const RegNames64: [16]str = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
const RegNames32: [16]str = ["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d"]
const RegNames16: [16]str = ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di", "r8w", "r9w", "r10w", "r11w", "r12w", "r13w", "r14w", "r15w"]
const RegNames8: [16]str = ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b"]
const CondNames: [16]str = ["o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"]
const AluNames: [8]str = ["add", "or", "adc", "sbb", "and", "sub", "xor", "cmp"]
const HexDigits: str = "0123456789abcdef"

// The expected listing: its text and the number of lines, and how many operands the open line has.
view struct Listing {
    text: List[u8]
    lines: int
    ops: int
}

// An empty listing.
NewListing(a: &Arena): Listing {
    return Listing(text: List[u8].New(a), lines: 0, ops: 0)
}

// Listing.Str appends s.
Listing.Str(mut self, s: str): OutOfMemory!void {
    for b in s.AsBytes() {
        try self.text.Push(b)
    }
}

// Listing.Mn starts a line with mnemonic mn.
Listing.Mn(mut self, mn: str): OutOfMemory!void {
    try self.Str(mn)
    self.ops = 0
}

// Listing.Mn2 starts a line with the mnemonic `stem` + `cc` (`cmovge`, `setne`).
Listing.Mn2(mut self, stem: str, cc: Cond): OutOfMemory!void {
    try self.Str(stem)
    try self.Mn(CondNames[Cast[int](u8(cc))])
}

// Listing.Sep writes the separator before the next operand: a tab after the mnemonic, then `, `.
Listing.Sep(mut self): OutOfMemory!void {
    try self.Str(if self.ops == 0 { "\t" } else { ", " })
    self.ops += 1
}

// Listing.End ends the line.
Listing.End(mut self): OutOfMemory!void {
    try self.text.Push(10)
    self.lines += 1
}

// Listing.Line appends a whole line with no operand.
Listing.Line(mut self, mn: str): OutOfMemory!void {
    try self.Mn(mn)
    try self.End()
}

// RegName is r's name at width w.
RegName(w: Width, r: Gpr): str {
    i := Cast[int](u8(r))
    return match w {
        .W8 { RegNames8[i] }
        .W16 { RegNames16[i] }
        .W32 { RegNames32[i] }
        .W64 { RegNames64[i] }
    }
}

// Listing.Reg appends register operand r at width w.
Listing.Reg(mut self, w: Width, r: Gpr): OutOfMemory!void {
    try self.Sep()
    try self.Str(RegName(w, r))
}

// Listing.Hex appends v as LLVM prints a number: `0x` and lowercase hex digits, `-0x` for a negative v.
Listing.Hex(mut self, v: i64): OutOfMemory!void {
    var u := Trunc[u64](v)
    if v < 0 {
        try self.text.Push(45)
        u = 0 -% u
    }
    try self.Str("0x")
    var digits: [16]u8 = [0; 16]
    var n := 0
    for {
        digits[n] = HexDigits.AsBytes()[Cast[int](u & 15)]
        n += 1
        u = u >> 4
        if u == 0 {
            break
        }
    }
    for k in 0..n {
        try self.text.Push(digits[n - 1 - k])
    }
}

// Listing.Imm appends an immediate operand.
Listing.Imm(mut self, v: i64): OutOfMemory!void {
    try self.Sep()
    try self.Hex(v)
}

// FullImm is how LLVM prints a full-width immediate at width w: signed at W8 and W64, unsigned at W16 and W32.
FullImm(w: Width, imm: i32): i64 {
    return match w {
        .W8 { i64(Trunc[i8](imm)) }
        .W16 { i64(Trunc[u16](imm)) }
        .W32 { i64(Trunc[u32](imm)) }
        .W64 { i64(imm) }
    }
}

// SizeName is the `ptr` keyword of a memory operand of width w.
SizeName(w: Width): str {
    return match w {
        .W8 { "byte ptr " }
        .W16 { "word ptr " }
        .W32 { "dword ptr " }
        .W64 { "qword ptr " }
    }
}

// Listing.Mem appends memory operand m, with the size keyword of width w when `sized` (lea has none): `[base +
// 4*index - 0x8]`, with no `1*` and no zero displacement.
Listing.Mem(mut self, sized: bool, w: Width, m: &Mem): OutOfMemory!void {
    try self.Sep()
    if sized {
        try self.Str(SizeName(w))
    }
    try self.Addr(m)
}

// Listing.Addr appends the bracketed address of m (Listing.Mem's operand without its separator and size keyword).
Listing.Addr(mut self, m: &Mem): OutOfMemory!void {
    try self.Str("[")
    if b := m.base {
        try self.Str(RegNames64[Cast[int](u8(b))])
    }
    if ix := m.index {
        try self.Str(" + ")
        if m.scale != Scale.S1 {
            try self.Str(match m.scale {
                .S1 { "" }
                .S2 { "2*" }
                .S4 { "4*" }
                .S8 { "8*" }
            })
        }
        try self.Str(RegNames64[Cast[int](u8(ix))])
    }
    if m.disp != 0 {
        try self.Str(if m.disp < 0 { " - " } else { " + " })
        try self.Hex(if m.disp < 0 { 0 - i64(m.disp) } else { i64(m.disp) })
    }
    try self.Str("]")
}
