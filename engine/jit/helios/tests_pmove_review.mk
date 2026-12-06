// Why: Randomized stress testing is needed to ensure the parallel-move resolver handles arbitrary combinations of GPR/XMM registers, stack slots, constants, and multi-length mixed cycles without touching pinned registers.
// What: `PmoveRng`, `PmoveGprs`, `PmoveUniverse`, `PmoveUniverseLen`, `PmoveIsFloat`, `PmoveNoPinned`, `PmoveCheck`, `PmoveCycleLoc`, and 2 property `test` blocks.
// How: Generates seeded random parallel move sets and cycles of length 2..9 across GPRs, XMMs, and stack slots, checking `PmoveAgrees` and verifying pinned registers are never clobbered or accepted as inputs.

import helios_ir
import layout

// A deterministic generator (xorshift64).
struct PmoveRng {
    s: u64
}

PmoveRng.Next(mut self): u64 {
    var x := self.s
    x ^= x << 13
    x ^= x >> 7
    x ^= x << 17
    self.s = x
    return x
}

// A number in 0..n.
PmoveRng.Below(mut self, n: int): int {
    return Trunc[int](self.Next() % Cast[u64](n))
}

const PmoveGprs: []helios_ir.Gpr = [
    helios_ir.Gpr.Rax, helios_ir.Gpr.Rcx, helios_ir.Gpr.Rdx, helios_ir.Gpr.Rbx, helios_ir.Gpr.Rsi, helios_ir.Gpr.Rdi,
    helios_ir.Gpr.R8, helios_ir.Gpr.R9, helios_ir.Gpr.R10, helios_ir.Gpr.R12, helios_ir.Gpr.R13,
]

// Location `k` of the test universe: the 11 allocatable general registers, xmm0..xmm14, then slots -4..-16.
PmoveUniverse(k: int): helios_ir.Location {
    if k < 11 {
        return helios_ir.Location.InGpr(PmoveGprs[k])
    }
    if k < 26 {
        return helios_ir.Location.InXmm(Trunc[u8](k - 11))
    }
    return helios_ir.Location.InSlot(Trunc[i32](-4 - (k - 26)))
}

const PmoveUniverseLen: int = 39

// True when location `k` holds a double: an XMM register, or a slot `float_slots` marks.
PmoveIsFloat(k: int, float_slots: u64): bool {
    return (k >= 11 && k < 26) || (k >= 26 && ((float_slots >> Cast[u64](k - 26)) & 1) != 0)
}

// True when no move of `out` names a pinned register.
PmoveNoPinned(out: []helios_ir.MachMove): bool {
    for m in out {
        if !m.src.Regs().Intersect(helios_ir.PinnedRegs()).IsEmpty() || !m.dst.Regs().Intersect(helios_ir.PinnedRegs()).IsEmpty() {
            return false
        }
    }
    return true
}

// True when resolving `moves` matches the reference and names no pinned register.
PmoveCheck(r: mut PmoveResolver, moves: []helios_ir.MachMove, a: &Arena): layout.CompileError!bool {
    if !(try PmoveAgrees(r, moves, a)) {
        return false
    }
    var out := List[helios_ir.MachMove].New(a)
    try r.Resolve(moves, mut out)
    return PmoveNoPinned(out.Items())
}

test "review P1: random parallel move sets resolve to sequences with the simultaneous effect" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var r := PmoveResolver.New(&arena)
    var rng := PmoveRng(s: 0x9E37_79B9_7F4A_7C15)
    var moves := List[helios_ir.MachMove].New(&arena)
    var order := [0; PmoveUniverseLen]
    for round in 0..2000 {
        float_slots := rng.Next()
        for k in 0..PmoveUniverseLen {
            order[k] = k
        }
        // A random choice of distinct destinations (a partial Fisher-Yates shuffle).
        n := 1 + rng.Below(16)
        moves.Clear()
        for j in 0..n {
            x := j + rng.Below(PmoveUniverseLen - j)
            t := order[j]
            order[j] = order[x]
            order[x] = t
            dk := order[j]
            fl := PmoveIsFloat(dk, float_slots)
            rep := if fl { helios_ir.Rep.Float64 } else { helios_ir.Rep.Tagged }
            // The source: a constant one time in ten, else any location of the destination's class.
            var src := helios_ir.Location.OfConst(Trunc[u32](round & 255))
            if rng.Below(10) != 0 {
                var sk := rng.Below(PmoveUniverseLen)
                for PmoveIsFloat(sk, float_slots) != fl {
                    sk = rng.Below(PmoveUniverseLen)
                }
                src = PmoveUniverse(sk)
            }
            moves.Push(helios_ir.MachMove(src: src, dst: PmoveUniverse(dk), rep: rep)) else { fail layout.CompileError.Internal() }
        }
        Assert(try PmoveCheck(mut r, moves.Items(), &arena))
    }
}

test "review P1: cycles of every length through registers, slots and both, general and XMM cycles in one set" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var r := PmoveResolver.New(&arena)
    var moves := List[helios_ir.MachMove].New(&arena)
    for size in 2..10 {
        // Shapes: 0 general registers, 1 general slots, 2 registers and slots alternating, 3 XMM registers and slots.
        for shape in 0..4 {
            moves.Clear()
            for j in 0..size {
                from := PmoveCycleLoc(shape, j)
                to := PmoveCycleLoc(shape, (j + 1) % size)
                rep := if shape == 3 { helios_ir.Rep.Float64 } else { helios_ir.Rep.Tagged }
                moves.Push(helios_ir.MachMove(src: from, dst: to, rep: rep)) else { fail layout.CompileError.Internal() }
            }
            // A second cycle of the other class in the same set, broken by the other scratch.
            other := if shape == 3 { 2 } else { 3 }
            for j in 0..3 {
                rep := if other == 3 { helios_ir.Rep.Float64 } else { helios_ir.Rep.Tagged }
                from := PmoveCycleLoc(other, 10 + j)
                to := PmoveCycleLoc(other, 10 + (j + 1) % 3)
                moves.Push(helios_ir.MachMove(src: from, dst: to, rep: rep)) else { fail layout.CompileError.Internal() }
            }
            Assert(try PmoveCheck(mut r, moves.Items(), &arena))
        }
    }
    // A pinned register is refused as a source or a destination.
    var out := List[helios_ir.MachMove].New(&arena)
    rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
    for p in [helios_ir.Gpr.Rsp, helios_ir.Gpr.Rbp, helios_ir.Gpr.R14, helios_ir.Gpr.R15] {
        Assert(PmoveRefused(mut r, [PmoveMv(helios_ir.Location.InGpr(p), rax, helios_ir.Rep.Tagged)][..], mut out))
        Assert(PmoveRefused(mut r, [PmoveMv(rax, helios_ir.Location.InGpr(p), helios_ir.Rep.Tagged)][..], mut out))
    }
}

// Location `j` of cycle shape `shape` (see the test): distinct places per `j` up to 13.
PmoveCycleLoc(shape: int, j: int): helios_ir.Location {
    return match shape {
        0 { helios_ir.Location.InGpr(PmoveGprs[j % 11]) }
        1 { helios_ir.Location.InSlot(Trunc[i32](-4 - j)) }
        2 { if j % 2 == 0 { helios_ir.Location.InGpr(PmoveGprs[(j / 2) % 11]) } else { helios_ir.Location.InSlot(Trunc[i32](-4 - j / 2)) } }
        _ { if j % 2 == 0 { helios_ir.Location.InXmm(Trunc[u8](j / 2)) } else { helios_ir.Location.InSlot(Trunc[i32](-10 - j / 2)) } }
    }
}
