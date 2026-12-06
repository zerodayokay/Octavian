// Why: Verifies via `llvm-mc -show-encoding` that every VEX and vector form selects the shortest legal encoding.
// What: `McFlags`, `McEncodings`, `Harness.Intent`, and `Harness.McCheck`.
// How: Un-swaps commuted VEX operands back to the caller's original order in the assembly listing and asserts byte-for-byte equality with `llvm-mc` encodings.

import std.simd

/// The llvm-mc flags: Intel syntax in, encodings shown, x86-64 Windows (the encodings are the same on every x86-64
/// target).
export const McFlags: [4]str = ["-triple=x86_64-pc-windows-msvc", "-show-encoding", "-x86-asm-syntax=intel", "-output-asm-variant=1"]

// Comma is the byte between two operands.
const Comma: u8 = 44

// PushBytes appends bs to out.
PushBytes(out: mut List[u8], bs: []u8): OutOfMemory!void {
    try out.Extend(bs)
}

// PushUnswapped appends line, `mn<TAB>d, x, y`, as `mn<TAB>d, y, x`: its last two operands swapped back.
PushUnswapped(out: mut List[u8], line: []u8): OutOfMemory!void {
    var last := -1
    var prev := -1
    for i in 0..line.Len() {
        if line[i] == Comma {
            prev = last
            last = i
        }
    }
    // INVARIANT TEST-SWAPMARK-OPS: SwapMark marks only VexOp's and Compares' three-operand register lines.
    Assert(prev >= 0)
    try PushBytes(out, line[0..prev + 2])
    try PushBytes(out, line[last + 2..])
    try PushBytes(out, line[prev..last])
}

// Harness.Intent is the expected listing as its forms were asked for: each line in `swaps` with its last two
// operands back in the caller's order.
Harness.Intent(&self, a: &Arena): OutOfMemory!str from a {
    text := self.want.text.Items()
    swaps := self.swaps.Items()
    var out := List[u8].New(a)
    var next := 0
    var line := 0
    var lo := 0
    for hi in 0..text.Len() {
        if text[hi] != 10 {
            continue
        }
        if next < swaps.Len() && swaps[next] == line {
            try PushUnswapped(mut out, text[lo..hi])
            next += 1
        } else {
            try PushBytes(mut out, text[lo..hi])
        }
        try out.Push(10)
        line += 1
        lo = hi + 1
    }
    // INVARIANT TEST-SWAPMARK-ORDER: SwapMark pushes each line once, in line order, while the line is open.
    Assert(next == swaps.Len())
    return str.From(out.Done()[..]) else { "" }
}

// HexVal is the value of hex digit b, or -1.
HexVal(b: u8): int {
    if b >= 48 && b <= 57 {
        return Cast[int](b - 48)
    }
    if b >= 97 && b <= 102 {
        return Cast[int](b - 87)
    }
    return -1
}

/// McEncodings returns the bytes of each `encoding: [0x.., ..]` of llvm-mc's output, concatenated, with the end
/// offset of each instruction in ends.
export McEncodings(a: &Arena, out: str, ends: mut List[int]): OutOfMemory!List[u8] from a {
    var bytes := List[u8].New(a)
    bs := out.AsBytes()
    var pos := 0
    for {
        k := out[pos..].Find("encoding: [") else {
            break
        }
        pos += k + 11
        for pos < bs.Len() && bs[pos] != 93 {
            // Each byte is `0x` and two digits (or one), then `,` or `]`.
            if bs[pos] == 120 {
                var v := 0
                pos += 1
                for pos < bs.Len() && HexVal(bs[pos]) >= 0 {
                    v = v * 16 + HexVal(bs[pos])
                    pos += 1
                }
                try bytes.Push(Trunc[u8](v))
            } else {
                pos += 1
            }
        }
        try ends.Push(bytes.Len())
    }
    return bytes
}

// Harness.McCheck assembles the listing as asked (Harness.Intent) with llvm-mc and returns how many forms' bytes
// differ from its encoding (printing up to 20), or -1 when no llvm-mc exists.
Harness.McCheck(&self, sys: &System): OutOfMemory!int {
    a := sys.arena
    intent := try self.Intent(a)
    src := try a.Fmt(".intel_syntax noprefix\n{w}", (w: intent))
    out := RunLlvm(sys, "llvm-mc", McFlags[..], src.AsBytes())
    if !out.found {
        return -1
    }
    var ends := List[int].New(a)
    mc := try McEncodings(a, out.text, mut ends)
    offs := self.form_off.Items()
    code := self.code.enc.Bytes()
    if ends.Len() != offs.Len() {
        sys.PrintErr("masm_x64 llvm-mc: {m} encodings for {n} forms\n", (m: ends.Len(), n: offs.Len())) else {}
        return offs.Len()
    }
    var bad := 0
    for k in 0..offs.Len() {
        lo := offs[k]
        hi := if k + 1 < offs.Len() { offs[k + 1] } else { code.Len() }
        mlo := if k > 0 { ends.Items()[k - 1] } else { 0 }
        mine := code[lo..hi]
        theirs := mc.Items()[mlo..ends.Items()[k]]
        if simd.Equal(mine, theirs) {
            continue
        }
        bad += 1
        if bad <= 20 {
            var hex := NewListing(a)
            for b in mine {
                try hex.Hex(i64(b))
                try hex.Str(" ")
            }
            try hex.Str("/ llvm-mc ")
            for b in theirs {
                try hex.Hex(i64(b))
                try hex.Str(" ")
            }
            hx := str.From(hex.text.Items()) else { "" }
            sys.PrintErr("masm_x64 llvm-mc form {k}: bytes {hx}\n", (k, hx)) else {}
        }
    }
    return bad
}
