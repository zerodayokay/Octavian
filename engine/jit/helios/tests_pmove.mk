// Why: The parallel-move resolver must lower register/slot/constant move sets into sequential instructions with identical simultaneous semantics, breaking cycles with scratch registers and rejecting invalid inputs.
// What: `PmoveState`, `PmoveCell`, `PmoveRead`, `PmoveWrite`, `PmoveInit`, `PmoveAgrees`, `PmoveRefused`, `PmoveMv`, and 3 `test` blocks covering chains/swaps/cycles, scratch cycle breaking (`r11`/`xmm15`), and invalid move-set refusals.
// How: Executes both the simultaneous move specification and the emitted sequential moves over `PmoveState` to verify exact register/slot equivalence.

import helios_ir
import layout

// A model machine state: what each register and slot -1..-16 holds (a value id), constants reading as 1000 + index.
struct PmoveState {
    regs: [32]u32
    slots: [16]u32
}

// The cell of `loc` in the model, as (array, index): 0 the registers, 1 the slots.
PmoveCell(loc: helios_ir.Location): int {
    return match loc.kind {
        .Gpr { int(loc.reg) }
        .Xmm { 16 + int(loc.reg) }
        .Slot { 32 + int(-loc.at) - 1 }
        _ { -1 }
    }
}

// The value at `loc`.
PmoveRead(s: &PmoveState, loc: helios_ir.Location): u32 {
    if loc.kind == helios_ir.LocKind.Const {
        return 1000 + Cast[u32](loc.at)
    }
    c := PmoveCell(loc)
    return if c < 32 { s.regs[c] } else { s.slots[c - 32] }
}

// Writes `v` to `loc`.
PmoveWrite(s: mut PmoveState, loc: helios_ir.Location, v: u32) {
    c := PmoveCell(loc)
    if c < 32 {
        s.regs[c] = v
    } else {
        s.slots[c - 32] = v
    }
}

// A model state where every register and slot holds a distinct value.
PmoveInit(): PmoveState {
    var s := PmoveState(regs: [0; 32], slots: [0; 16])
    for i in 0..32 {
        s.regs[i] = Trunc[u32](i + 1)
    }
    for i in 0..16 {
        s.slots[i] = Trunc[u32](100 + i)
    }
    return s
}

// True when resolving `moves` and running the sequence gives the parallel result in every non-scratch cell, and no
// emitted move is slot-to-slot.
PmoveAgrees(r: mut PmoveResolver, moves: []helios_ir.MachMove, a: &Arena): layout.CompileError!bool {
    var out := List[helios_ir.MachMove].New(a)
    try r.Resolve(moves, mut out)
    var par := PmoveInit()
    start := PmoveInit()
    for m in moves {
        PmoveWrite(mut par, m.dst, PmoveRead(&start, m.src))
    }
    var seq := PmoveInit()
    for m in out.Items() {
        if m.src.kind == helios_ir.LocKind.Slot && m.dst.kind == helios_ir.LocKind.Slot {
            return false
        }
        PmoveWrite(mut seq, m.dst, PmoveRead(&seq, m.src))
    }
    for i in 0..32 {
        if i != 11 && i != 31 && seq.regs[i] != par.regs[i] {
            return false
        }
    }
    for i in 0..16 {
        if seq.slots[i] != par.slots[i] {
            return false
        }
    }
    return true
}

// True when the resolver refuses `moves`.
PmoveRefused(r: mut PmoveResolver, moves: []helios_ir.MachMove, out: mut List[helios_ir.MachMove]): bool {
    r.Resolve(moves, out) else { return true }
    return false
}

// A move from `s` to `d` of representation `rep`.
PmoveMv(s: helios_ir.Location, d: helios_ir.Location, rep: helios_ir.Rep): helios_ir.MachMove {
    return helios_ir.MachMove(src: s, dst: d, rep: rep)
}

test "L7-16 parallel moves: chains, a swap, a three-cycle, fan-out, slots and constants match the parallel result" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var r := PmoveResolver.New(&arena)
    rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
    rcx := helios_ir.Location.InGpr(helios_ir.Gpr.Rcx)
    rdx := helios_ir.Location.InGpr(helios_ir.Gpr.Rdx)
    rbx := helios_ir.Location.InGpr(helios_ir.Gpr.Rbx)
    s4 := helios_ir.Location.InSlot(-4)
    s5 := helios_ir.Location.InSlot(-5)
    x0 := helios_ir.Location.InXmm(0)
    x1 := helios_ir.Location.InXmm(1)
    t := helios_ir.Rep.Tagged
    f := helios_ir.Rep.Float64
    // A chain: rax <- rcx <- rdx.
    Assert(try PmoveAgrees(mut r, [PmoveMv(rcx, rax, t), PmoveMv(rdx, rcx, t)][..], &arena))
    // A swap and a three-cycle at once, with a fan-out from rbx.
    Assert(try PmoveAgrees(mut r, [PmoveMv(rax, rcx, t), PmoveMv(rcx, rax, t), PmoveMv(rdx, s4, t), PmoveMv(s4, s5, t), PmoveMv(s5, rdx, t), PmoveMv(rbx, x0, t)][..], &arena))
    // A slot swap (a cycle whose every move is slot-to-slot) and an XMM swap.
    Assert(try PmoveAgrees(mut r, [PmoveMv(s4, s5, t), PmoveMv(s5, s4, t)][..], &arena))
    Assert(try PmoveAgrees(mut r, [PmoveMv(x0, x1, f), PmoveMv(x1, x0, f), PmoveMv(s4, s5, f), PmoveMv(s5, s4, f)][..], &arena))
    // A constant into a register another move reads first, and a self-move (dropped).
    Assert(try PmoveAgrees(mut r, [PmoveMv(helios_ir.Location.OfConst(3), rax, t), PmoveMv(rax, rcx, t), PmoveMv(rdx, rdx, t)][..], &arena))
}

test "L7-16 parallel moves: a cycle is broken by r11 for a general value and xmm15 for a double" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var r := PmoveResolver.New(&arena)
    rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
    rcx := helios_ir.Location.InGpr(helios_ir.Gpr.Rcx)
    var out := List[helios_ir.MachMove].New(&arena)
    try r.Resolve([PmoveMv(rax, rcx, helios_ir.Rep.Int32), PmoveMv(rcx, rax, helios_ir.Rep.Int32)][..], mut out)
    Assert(out.Len() == 3)
    var used_r11 := false
    for m in out.Items() {
        if m.dst.Same(helios_ir.Location.InGpr(helios_ir.Gpr.R11)) {
            used_r11 = true
        }
    }
    Assert(used_r11)
    out.Clear()
    x2 := helios_ir.Location.InXmm(2)
    x3 := helios_ir.Location.InXmm(3)
    try r.Resolve([PmoveMv(x2, x3, helios_ir.Rep.Float64), PmoveMv(x3, x2, helios_ir.Rep.Float64)][..], mut out)
    Assert(out.Len() == 3 && out[0].dst.Same(helios_ir.Location.InXmm(helios_ir.XmmScratch)))
    // No cycle, no scratch.
    out.Clear()
    try r.Resolve([PmoveMv(rax, rcx, helios_ir.Rep.Tagged)][..], mut out)
    Assert(out.Len() == 1 && out[0].src.Same(rax) && out[0].dst.Same(rcx))
}

test "L7-16 parallel moves: two moves to one place, a scratch register and a constant destination are refused" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var r := PmoveResolver.New(&arena)
    rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
    rcx := helios_ir.Location.InGpr(helios_ir.Gpr.Rcx)
    r11 := helios_ir.Location.InGpr(helios_ir.Gpr.R11)
    var out := List[helios_ir.MachMove].New(&arena)
    t := helios_ir.Rep.Tagged
    Assert(PmoveRefused(mut r, [PmoveMv(rax, rcx, t), PmoveMv(rcx, rcx, t)][..], mut out))
    Assert(PmoveRefused(mut r, [PmoveMv(r11, rcx, t)][..], mut out))
    Assert(PmoveRefused(mut r, [PmoveMv(rax, helios_ir.Location.OfConst(0), t)][..], mut out))
}
