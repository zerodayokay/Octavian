// Why: post-selection verifiers must accept clean x64 lowered code and detect broken maps, barriers, or masks.
//
// What: 6 unit tests running SpFirstFinding, BarrierCheck, and MmaskCheck over helios_x64.IselRun output.
//
// How: selects instructions for lifted IR with hand-built allocations and seeds unsorted/extra/missing
// stack-map entries, Addr-across-safepoint, missing/stray/unsafe-init barriers, and unmasked addresses.

import helios_ir
import helios_x64
import layout
import oct_heap.stack
import oct_object.elements
import oct_platform.cpu
import verify_rel

// No stack-map slots.
const RowsTNoSlots: []helios_ir.MachMapSlot = []

// An allocation of `lf` keeping each vreg in `locs[v]` everywhere (a constant with none read as its constant), with
// stack map `map` at every safepoint.
RowsTAlloc(a: &Arena, lf: &helios_ir.MachFunc, locs: []helios_ir.Location, map: []helios_ir.MachMapSlot): layout.CompileError!helios_ir.MachAlloc from a {
    var b := try helios_ir.MachAllocBuild.New(a, lf)
    n := lf.InstCount()
    for ii in 0..n {
        i := Trunc[u32](ii)
        for k, o in lf.Operands(i) {
            var loc := locs[int(o.vreg)]
            if loc.IsNone() && lf.VregAt(o.vreg).konst != helios_ir.NoConst {
                loc = helios_ir.Location.OfConst(lf.VregAt(o.vreg).konst)
            }
            try b.SetOperandLoc(lf, i, k, loc)
        }
        if (lf.InstAt(i).flags & helios_ir.InstSafepoint) != 0 {
            try b.AddStackMap(i, map)
        }
    }
    for vi in 0..lf.VregCount() {
        if locs[vi].IsReg() || locs[vi].kind == helios_ir.LocKind.Slot {
            try b.AddRange(Trunc[u32](vi), 0, Trunc[u32](n * 2 + 2), locs[vi])
        }
    }
    // Spill slots -4 to -7.
    b.SetFrameSlots(4)
    return try b.Finish(a)
}

// `g` (one block) lifted, allocated by `locs` and `map`, and selected.
RowsTSelect(a: &Arena, g: &helios_ir.Graph, locs: []helios_ir.Location, map: []helios_ir.MachMapSlot): layout.CompileError!helios_x64.IselOut from a {
    order := [helios_ir.BlockId(0)]
    lf := try helios_ir.MachLift(g, order[..], helios_ir.Abi.Win64, a)
    la := try RowsTAlloc(a, &lf, locs, map)
    return try helios_x64.IselRun(g, &lf, &la, cpu.FeatureSet.Baseline, a)
}

// One location per node of `g`, all none.
RowsTLocs(a: &Arena, g: &helios_ir.Graph): layout.CompileError!mut []helios_ir.Location from a {
    var locs := a.Slice[helios_ir.Location](g.NodeCount()) else { fail layout.CompileError.Internal() }
    locs.Fill(helios_ir.Location.None())
    return locs
}

// A general register.
RowsTR(r: helios_ir.Gpr): helios_ir.Location {
    return helios_ir.Location.InGpr(r)
}

// The first selected instruction of opcode `op`, or NoMachIndex.
RowsTFind(f: &helios_ir.MachFunc, op: helios_x64.MopX64): u32 {
    for ii in 0..f.InstCount() {
        if f.InstAt(Trunc[u32](ii)).op == u16(op) {
            return Trunc[u32](ii)
        }
    }
    return helios_ir.NoMachIndex
}

// ---- Safepoints (CT3.2, CT3.3, J26) ----

// An allocation (a safepoint) with the reference `p` live across it in slot -4; with `addr`, also a decoded address
// of the new object live across a second allocation.
RowsTSafepoints(a: &Arena, addr: bool): layout.CompileError!helios_x64.IselOut from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    o := try g.AddImm(b0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 7, helios_ir.NoInputs)
    if addr {
        d := try g.Add(b0, helios_ir.Op.DecodeIndex, helios_ir.Rep.Addr, [o][..])
        o2 := try g.AddImm(b0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 7, helios_ir.NoInputs)
        r := try g.AddImm(b0, helios_ir.Op.LoadRaw, helios_ir.Rep.Word64, 8, [d][..])
        _ = try g.SetReturn(b0, r)
        var locs := try RowsTLocs(a, &g)
        locs[int(p)] = helios_ir.Location.InSlot(-4)
        locs[int(o)] = RowsTR(helios_ir.Gpr.Rax)
        locs[int(d)] = helios_ir.Location.InSlot(-5)
        locs[int(o2)] = RowsTR(helios_ir.Gpr.Rax)
        locs[int(r)] = RowsTR(helios_ir.Gpr.Rax)
        return try RowsTSelect(a, &g, locs[..], [helios_ir.MachMapSlot(slot: -4, index: false)][..])
    }
    _ = try g.SetReturn(b0, p)
    var locs := try RowsTLocs(a, &g)
    locs[int(p)] = helios_ir.Location.InSlot(-4)
    locs[int(o)] = RowsTR(helios_ir.Gpr.Rax)
    return try RowsTSelect(a, &g, locs[..], [helios_ir.MachMapSlot(slot: -4, index: false)][..])
}

// The table of `out`'s one safepoint at pc 0x20, built from its map with `extra` added.
RowsTTable(a: &Arena, out: &helios_x64.IselOut, extra: []helios_ir.MachMapSlot): layout.CompileError![]u32 from a {
    var b := try helios_x64.SmapBuild.New(a)
    al := RowsTFind(&out.func, helios_x64.MopX64.AllocInline)
    var slots := List[helios_ir.MachMapSlot].New(a)
    for s in out.alloc.StackMap(al) {
        slots.Push(s) else { fail layout.CompileError.Internal() }
    }
    for s in extra {
        slots.Push(s) else { fail layout.CompileError.Internal() }
    }
    try b.Add(a, 0x20, slots.Items())
    return try b.Finish(a)
}

// A slot word of `oct_heap.stack`'s format.
RowsTWord(off: i64, tagged: bool): u32 {
    return stack.EncodeMapSlot(off, tagged) else { 0 }
}

test "rows_sp CT3.2, CT3.3, J26: the selected form and its table pass; each seeded violation is found" (sys: &System) {
    a := sys.arena
    out := try RowsTSafepoints(a, false)
    words := try RowsTTable(a, &out, RowsTNoSlots)
    pcs := [u32(0x20)]
    Assert((try SpFirstFinding(&out.func, &out.alloc, words, pcs[..], a)).IsNone())
    // CT3.3: the slot recorded as a cage index where the allocation holds a tagged word.
    al := RowsTFind(&out.func, helios_x64.MopX64.AllocInline)
    var bad := try helios_x64.SmapBuild.New(a)
    try bad.Add(a, 0x20, [helios_ir.MachMapSlot(slot: -4, index: true)][..])
    flipped := try bad.Finish(a)
    x1 := SpCheckTable(&out.func, &out.alloc, flipped, pcs[..])
    Assert(x1.IsSome())
    if x := x1 {
        Assert(x.row == SpRow.Ct33Bit && x.inst == al)
    }
    // CT3.2: a map with no closure slot (written by hand: the builder always adds it).
    noclosure := [u32(1), 0x20, 3, 1, RowsTWord(-32, true)]
    x2 := SpCheckTable(&out.func, &out.alloc, noclosure[..], pcs[..])
    Assert(x2.IsSome())
    if x := x2 {
        Assert(x.row == SpRow.Ct32Closure)
    }
    // CT3.2: a slot that is not a native-frame slot below the fixed ones (the descriptor word, [rbp-8]).
    extra := try RowsTTable(a, &out, [helios_ir.MachMapSlot(slot: -1, index: false)][..])
    x3 := SpCheckTable(&out.func, &out.alloc, extra, pcs[..])
    Assert(x3.IsSome())
    if x := x3 {
        Assert(x.row == SpRow.Ct32Slot && x.slot == -8)
    }
    // CT3.2: the safepoint's return pc has no record.
    x4 := SpCheckTable(&out.func, &out.alloc, words, [u32(0x24)][..])
    Assert(x4.IsSome())
    if x := x4 {
        Assert(x.row == SpRow.Ct32Missing)
    }
    // CT3.2: pcs out of order break the reader's binary search.
    unsorted := [u32(2), 0x30, 0x20, 5, 5, 1, RowsTWord(-24, true)]
    x5 := SpCheckTable(&out.func, &out.alloc, unsorted[..], pcs[..])
    Assert(x5.IsSome())
    if x := x5 {
        Assert(x.row == SpRow.Ct32Order)
    }
    // Even an allocation with no live references needs a map for the closure at its safepoint.
    var missing := try helios_ir.MachAllocBuild.New(a, &out.func)
    no_map := try missing.Finish(a)
    x6 := SpCheckTable(&out.func, &no_map, [u32(0)][..], pcs[0..0])
    if x := x6 {
        Assert(x.row == SpRow.Ct32Missing && x.inst == al)
    } else {
        Assert(false)
    }
    // A malformed table cannot trace one slot twice or use a header word as its map index.
    duplicate := [u32(1), 0x20, 3, 3, RowsTWord(-32, true), RowsTWord(-32, true), RowsTWord(-24, true)]
    Assert(SpCheckTable(&out.func, &out.alloc, duplicate[..], pcs[..]).IsSome())
    header := [u32(1), 0x20, 1, 0]
    Assert(SpCheckTable(&out.func, &out.alloc, header[..], pcs[..]).IsSome())
    Assert(SpCheckTable(&out.func, &out.alloc, [u32(0)][..], pcs[..]).IsSome())
    // A second claimed pc is not a match, even with the first record present.
    Assert(SpCheckTable(&out.func, &out.alloc, words, [u32(0x20), 0x20][..]).IsSome())
}

test "rows_sp J26 and CT3.3: a decoded address across a safepoint is found in the selected form" (sys: &System) {
    a := sys.arena
    out := try RowsTSafepoints(a, true)
    words := try RowsTTable(a, &out, RowsTNoSlots)
    x := try SpFirstFinding(&out.func, &out.alloc, words, [u32(0x20)][..], a)
    Assert(x.IsSome())
    if y := x {
        Assert(y.row == SpRow.J26)
        if z := y.alloc {
            Assert(z.row == verify_rel.AllocRow.J26Addr)
        }
    }
}

// ---- Barriers (CT6.1, CT6.4, BR4) ----

// A store of `v` into field 24 of `obj` with store flags `flags`, after `pre` (0 none, 1 an allocation as the object,
// 2 an allocation then a collecting call), built into `g` and selected.
RowsTStore(a: &Arena, g: mut helios_ir.Graph, flags: u8, pre: int): layout.CompileError!helios_x64.IselOut from a {
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs)
    v := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    var obj := p
    var locs_o := helios_ir.NoNode
    var call := helios_ir.NoNode
    if pre >= 1 {
        obj = try g.AddImm(b0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 7, helios_ir.NoInputs)
        locs_o = obj
    }
    if pre >= 2 {
        call = try g.AddImm(b0, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, 9, helios_ir.NoInputs)
        try g.SetFlags(call, helios_ir.CallMayCollect)
    }
    st := try g.AddImm(b0, helios_ir.Op.StoreField, helios_ir.Rep.None, 24, [obj, v][..])
    try g.SetFlags(st, flags)
    _ = try g.SetReturn(b0, v)
    var locs := try RowsTLocs(a, &*g)
    locs[int(p)] = RowsTR(helios_ir.Gpr.Rsi)
    locs[int(v)] = RowsTR(helios_ir.Gpr.Rdi)
    if locs_o != helios_ir.NoNode {
        locs[int(locs_o)] = RowsTR(helios_ir.Gpr.Rbx)
    }
    if call != helios_ir.NoNode {
        locs[int(call)] = RowsTR(helios_ir.Gpr.Rax)
    }
    return try RowsTSelect(a, &*g, locs[..], RowsTNoSlots)
}

// A store of the tagged `v` to element `i` of an Any store `s` (kind PackedAny) with store flags `flags`, built into
// `g` and selected.
RowsTElemStore(a: &Arena, g: mut helios_ir.Graph, flags: u8): layout.CompileError!helios_x64.IselOut from a {
    b0 := try g.AddBlock()
    s := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs)
    i := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    v := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
    st := try g.AddImm(b0, helios_ir.Op.StoreElement, helios_ir.Rep.None, u64(elements.KindPackedAny), [s, i, v][..])
    try g.SetFlags(st, flags)
    _ = try g.SetReturn(b0, v)
    var locs := try RowsTLocs(a, &*g)
    locs[int(s)] = RowsTR(helios_ir.Gpr.Rsi)
    locs[int(i)] = RowsTR(helios_ir.Gpr.Rcx)
    locs[int(v)] = RowsTR(helios_ir.Gpr.Rdi)
    return try RowsTSelect(a, &*g, locs[..], RowsTNoSlots)
}

// The row of `f`'s first barrier finding; an error when there is none.
RowsTBarrierRow(a: &Arena, f: &helios_ir.MachFunc, g: &helios_ir.Graph): layout.CompileError!BarrierRow {
    x := try BarrierCheck(f, g, a)
    y := x else { fail layout.CompileError.Internal() }
    return y.row
}

test "rows_barrier CT6.1, CT6.4, BR4: selected stores pass; a missing, a stray and a wrongly elided barrier are found" (sys: &System) {
    a := sys.arena
    // A reference store with its barrier. Selection refuses BR4's initializing reference form until
    // can distinguish new nursery from new old cells without logging a stale word.
    var g1 := helios_ir.Graph.New(a)
    withb := try RowsTStore(a, mut g1, helios_ir.StoreBarrier, 0)
    Assert(RowsTFind(&withb.func, helios_x64.MopX64.Barrier) + 1 == RowsTFind(&withb.func, helios_x64.MopX64.StoreCage64))
    Assert((try BarrierCheck(&withb.func, &g1, a)).IsNone())
    var g2 := helios_ir.Graph.New(a)
    var refused := false
    _ = RowsTStore(a, mut g2, helios_ir.StoreInit, 1) else { refused = true }
    Assert(refused)
    // No intervening safepoint does not prove nursery placement. The ordinary barrier is also wrong here.
    var g_init := helios_ir.Graph.New(a)
    init := try RowsTStore(a, mut g_init, helios_ir.StoreBarrier, 1)
    st_init := RowsTFind(&init.func, helios_x64.MopX64.StoreCage64)
    try g_init.SetFlags(init.func.InstAt(st_init).node, helios_ir.StoreInit)
    init_bare := try RowsTWithout(a, &init.func, helios_x64.MopX64.Barrier)
    Assert((try RowsTBarrierRow(a, &init_bare, &g_init)) == BarrierRow.Br4Placement)
    Assert((try RowsTBarrierRow(a, &init.func, &g_init)) == BarrierRow.Br4Placement)
    // CT6.1: a reference store with no barrier into a cell that is not new.
    bare := try RowsTWithout(a, &withb.func, helios_x64.MopX64.Barrier)
    Assert((try RowsTBarrierRow(a, &bare, &g1)) == BarrierRow.Ct61Missing)
    // BR4: an initializing store's barrier elided across a collecting call after the allocation.
    var g4 := helios_ir.Graph.New(a)
    late := try RowsTStore(a, mut g4, helios_ir.StoreBarrier, 2)
    st_late := RowsTFind(&late.func, helios_x64.MopX64.StoreCage64)
    try g4.SetFlags(late.func.InstAt(st_late).node, helios_ir.StoreInit)
    late_bare := try RowsTWithout(a, &late.func, helios_x64.MopX64.Barrier)
    Assert((try RowsTBarrierRow(a, &late_bare, &g4)) == BarrierRow.Br4Safepoint)
    // An element store, whose address is computed in the scratch: with its barrier it passes; without, CT6.1.
    var g5 := helios_ir.Graph.New(a)
    elem := try RowsTElemStore(a, mut g5, helios_ir.StoreBarrier)
    Assert(RowsTFind(&elem.func, helios_x64.MopX64.Barrier) < RowsTFind(&elem.func, helios_x64.MopX64.StoreCage64))
    Assert((try BarrierCheck(&elem.func, &g5, a)).IsNone())
    bare_elem := try RowsTWithout(a, &elem.func, helios_x64.MopX64.Barrier)
    Assert((try RowsTBarrierRow(a, &bare_elem, &g5)) == BarrierRow.Ct61Missing)
    var g6 := helios_ir.Graph.New(a)
    refused = false
    _ = RowsTElemStore(a, mut g6, helios_ir.StoreInit | helios_ir.StoreBarrier) else { refused = true }
    Assert(refused)
    // CT6.4: a barrier that no store follows (written by hand: selection emits one only before its store).
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    o := try f.AddVreg(helios_ir.Rep.Index32, helios_ir.NoNode)
    v := try f.AddVreg(helios_ir.Rep.Tagged, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(u16(helios_x64.MopX64.Barrier), 24, 0, helios_ir.RegSet.None())
    try f.UseFixed(o, RowsTR(helios_ir.Gpr.Rsi))
    try f.UseFixed(v, RowsTR(helios_ir.Gpr.Rdi))
    _ = try f.AddInst(u16(helios_x64.MopX64.LoadCage64), 24, 0, helios_ir.RegSet.None())
    try f.DefFixed(v, RowsTR(helios_ir.Gpr.Rdi))
    try f.UseFixed(o, RowsTR(helios_ir.Gpr.Rsi))
    _ = try f.AddInst(u16(helios_x64.MopX64.Return), 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.UseFixed(v, RowsTR(helios_ir.Gpr.Rax))
    try f.Finish(a)
    empty := helios_ir.Graph.New(a)
    Assert((try RowsTBarrierRow(a, &f, &empty)) == BarrierRow.Ct64Stray)
}

// ---- Masks (J35) ----

// An element load from the Any store `s`, built into `g`: its index a `Word64` masked (`mask` 1 CageMask, 2
// IndexClamp) and converted to the element index's `Int32`, as the lowering emits it, or an unmasked `Int32`
// parameter (0); selected.
RowsTElement(a: &Arena, g: mut helios_ir.Graph, mask: int): layout.CompileError!helios_x64.IselOut from a {
    b0 := try g.AddBlock()
    s := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs)
    i := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    n := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
    raw := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0 + 3, helios_ir.NoInputs)
    var m := helios_ir.NoNode
    var idx := raw
    if mask == 1 {
        m = try g.AddImm(b0, helios_ir.Op.CageMask, helios_ir.Rep.Word64, 0xFFFF, [i][..])
    } else if mask == 2 {
        m = try g.Add(b0, helios_ir.Op.IndexClamp, helios_ir.Rep.Word64, [i, n][..])
    }
    if m != helios_ir.NoNode {
        idx = try g.Add(b0, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [m][..])
    }
    el := try g.AddImm(b0, helios_ir.Op.LoadElement, helios_ir.Rep.Tagged, u64(elements.KindPackedAny), [s, idx][..])
    _ = try g.SetReturn(b0, el)
    var locs := try RowsTLocs(a, &*g)
    locs[int(s)] = RowsTR(helios_ir.Gpr.Rsi)
    locs[int(i)] = RowsTR(helios_ir.Gpr.Rdi)
    locs[int(n)] = RowsTR(helios_ir.Gpr.R8)
    locs[int(raw)] = RowsTR(helios_ir.Gpr.R9)
    if m != helios_ir.NoNode {
        locs[int(m)] = RowsTR(helios_ir.Gpr.Rdx)
        locs[int(idx)] = RowsTR(helios_ir.Gpr.Rcx)
    }
    locs[int(el)] = RowsTR(helios_ir.Gpr.Rax)
    return try RowsTSelect(a, &*g, locs[..], RowsTNoSlots)
}

// `src` with every instruction of opcode `drop` left out (a selection that lost it), finished.
RowsTWithout(a: &Arena, src: &helios_ir.MachFunc, drop: helios_x64.MopX64): layout.CompileError!helios_ir.MachFunc from a {
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    for vi in 0..src.VregCount() {
        x := src.VregAt(Trunc[u32](vi))
        _ = try f.AddVreg(x.rep, x.node)
    }
    _ = try f.StartBlock(helios_ir.NoBlock)
    for ii in 0..src.InstCount() {
        ins := src.InstAt(Trunc[u32](ii))
        if ins.op == u16(drop) {
            continue
        }
        _ = try f.AddInst(ins.op, ins.imm, ins.flags, ins.clobbers)
        try f.SetInstNode(Trunc[u32](f.InstCount() - 1), ins.node)
        for o in src.Operands(Trunc[u32](ii)) {
            try f.AddOperand(o)
        }
    }
    try f.Finish(a)
    return f
}

test "rows_mmask J35 after lowering: masked and clamped element indexes pass; an unmasked or dropped one is found" (sys: &System) {
    a := sys.arena
    for mask in [1, 2] {
        var g := helios_ir.Graph.New(a)
        out := try RowsTElement(a, mut g, mask)
        Assert((try MmaskCheck(&out.func, &g, a)).IsNone())
    }
    // An index that is no mask's value: found at the element's access, naming the index.
    var g := helios_ir.Graph.New(a)
    out := try RowsTElement(a, mut g, 0)
    x := try MmaskCheck(&out.func, &g, a)
    Assert(x.IsSome())
    if y := x {
        Assert(y.inst == RowsTFind(&out.func, helios_x64.MopX64.LoadCage64) && y.vreg == helios_ir.Vreg(3))
    }
    // A mask the IR kept but the selection dropped (the mask's `and`, the clamp's `cmov`): the conversion's source has
    // no mask instruction behind it.
    var g2 := helios_ir.Graph.New(a)
    out2 := try RowsTElement(a, mut g2, 1)
    lost := try RowsTWithout(a, &out2.func, helios_x64.MopX64.And64I)
    Assert((try MmaskCheck(&lost, &g2, a)).IsSome())
    // The masked add is still present, but the memory operand no longer gets its result.
    unlinked := try RowsTWithout(a, &out2.func, helios_x64.MopX64.Add64)
    Assert((try MmaskCheck(&unlinked, &g2, a)).IsSome())
    wrong_start := try RowsTWithout(a, &out2.func, helios_x64.MopX64.LoadCage32)
    Assert((try MmaskCheck(&wrong_start, &g2, a)).IsSome())
    bad_mask := RowsTFind(&out2.func, helios_x64.MopX64.And64I)
    try g2.SetImm(out2.func.InstAt(bad_mask).node, 0xFF)
    Assert((try MmaskCheck(&out2.func, &g2, a)).IsSome())
    var g3 := helios_ir.Graph.New(a)
    out3 := try RowsTElement(a, mut g3, 2)
    lost3 := try RowsTWithout(a, &out3.func, helios_x64.MopX64.Cmov64)
    Assert((try MmaskCheck(&lost3, &g3, a)).IsSome())
}

test "rows_mmask J35 checks the offset through lea into a folded memory compare" (sys: &System) {
    a := sys.arena
    for masked in [false, true] {
        var g := helios_ir.Graph.New(a)
        b := try g.AddBlock()
        base := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Addr, helios_ir.ParamArg0, helios_ir.NoInputs)
        off := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
        want := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
        idx := if masked { try g.AddImm(b, helios_ir.Op.CageMask, helios_ir.Rep.Word64, 0xFFFF, [off][..]) } else { off }
        addr := try g.Add(b, helios_ir.Op.AddrAdd, helios_ir.Rep.Addr, [base, idx][..])
        got := try g.AddImm(b, helios_ir.Op.LoadRaw, helios_ir.Rep.Word64, 0, [addr][..])
        eq := try g.Add(b, helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, [got, want][..])
        _ = try g.SetReturn(b, eq)
        var locs := try RowsTLocs(a, &g)
        locs[int(base)] = RowsTR(helios_ir.Gpr.Rsi)
        locs[int(off)] = RowsTR(helios_ir.Gpr.Rdx)
        locs[int(want)] = RowsTR(helios_ir.Gpr.Rdi)
        locs[int(idx)] = RowsTR(helios_ir.Gpr.Rdx)
        locs[int(addr)] = RowsTR(helios_ir.Gpr.R8)
        locs[int(got)] = RowsTR(helios_ir.Gpr.R9)
        locs[int(eq)] = RowsTR(helios_ir.Gpr.Rax)
        out := try RowsTSelect(a, &g, locs[..], RowsTNoSlots)
        folded := RowsTFind(&out.func, helios_x64.MopX64.Cmp64M)
        Assert(folded != helios_ir.NoMachIndex && out.func.Operands(folded).Len() == 2)
        finding := try MmaskCheck(&out.func, &g, a)
        if masked {
            Assert(finding.IsNone())
        } else if f := finding {
            Assert(f.inst == folded && f.vreg == addr)
        } else {
            Assert(false)
        }
    }
}

test "rows_barrier CT6.1 refuses a raw reference store even if its mark is missing" (sys: &System) {
    a := sys.arena
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    addr := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Addr, helios_ir.ParamArg0, helios_ir.NoInputs)
    ref := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    st := try g.AddImm(b, helios_ir.Op.StoreRaw, helios_ir.Rep.None, 0, [addr, ref][..])
    _ = try g.SetReturn(b, ref)
    locs := [RowsTR(helios_ir.Gpr.Rsi), RowsTR(helios_ir.Gpr.Rax), helios_ir.Location.None(), helios_ir.Location.None()]
    for flags in [u8(0), helios_ir.StoreInit, helios_ir.StoreBarrier] {
        try g.SetFlags(st, flags)
        var refused := false
        _ = RowsTSelect(a, &g, locs[..], RowsTNoSlots) else { refused = true }
        Assert(refused)
    }
}
