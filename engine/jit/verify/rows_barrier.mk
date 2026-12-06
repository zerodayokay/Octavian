// Why: lowered machine code must pair every non-initializing reference cell store with a write barrier.
//
// What: BarrierRow, BarrierFinding, BarrierCheck, and BarrierVerify.
//
// How: inspects StoreField/StoreElement machine stores and Barrier ops to verify CT6.1 (preceding
// matching barrier with no intervening safepoint), CT6.4 (no stray barriers), and BR4 (StoreInit safety).

import helios_ir
import helios_x64
import layout

/// What a barrier finding is about.
export enum BarrierRow: u8 {
    /// CT6.1: a reference store with no barrier before it, and no initializing store either.
    Ct61Missing
    /// CT6.4: a barrier no reference store follows (a load or nothing carries it).
    Ct64Stray
    /// BR4: an initializing store with no barrier where a safepoint may run between the allocation and the store.
    Br4Safepoint
    /// BR4: nothing proves nursery placement or supplies the old-space initialization test.
    Br4Placement
}

/// One barrier finding: the row and the instruction (the store, or the stray barrier).
export struct BarrierFinding {
    /// The row that failed.
    export row: BarrierRow
    /// The instruction.
    export inst: u32
}

// The error an exhausted arena becomes.
BarOom(): layout.CompileError {
    return helios_ir.LimitError()
}

// The defining instruction of each vreg of `f` (NoMachIndex for a block parameter or none).
BarDefs(f: &helios_ir.MachFunc, a: &Arena): layout.CompileError!mut []u32 from a {
    var defs := a.Slice[u32](f.VregCount()) else { fail BarOom() }
    defs.Fill(helios_ir.NoMachIndex)
    for ii in 0..f.InstCount() {
        for o in f.Operands(Trunc[u32](ii)) {
            if o.kind != helios_ir.OperandKind.Use {
                defs[int(o.vreg)] = Trunc[u32](ii)
            }
        }
    }
    return defs
}

// A cell store's object and value.
struct BarStore {
    node: helios_ir.NodeId
    obj: helios_ir.Vreg
    val: helios_ir.Vreg
    idx: helios_ir.Vreg
    operand: u64
    at: u32
}

// The object and value of instruction `i` when it stores a reference into a cell (see the file comment), else none.
BarStoreOf(f: &helios_ir.MachFunc, g: &helios_ir.Graph, i: u32): ?BarStore {
    ins := f.InstAt(i)
    info := helios_x64.MopInfoOfTag(ins.op) else { return none }
    if info.shape != helios_x64.MopShape.UX && info.shape != helios_x64.MopShape.UA {
        return none
    }
    n := ins.node
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() {
        return none
    }
    op := g.Op(n)
    ops := f.Operands(i)
    if (op != helios_ir.Op.StoreField && op != helios_ir.Op.StoreElement) || ops.Len() == 0 {
        return none
    }
    if !f.VregAt(ops[0].vreg).rep.IsReference() {
        return none
    }
    idx := if op == helios_ir.Op.StoreElement { g.Input(n, 1) } else { helios_ir.NoVreg }
    operand := if op == helios_ir.Op.StoreElement {
        helios_x64.MopDisp(Trunc[i32](layout.ElemsHeaderBytes), 3)
    } else {
        helios_x64.MopDisp(Trunc[i32](ins.imm), 0)
    }
    return some(BarStore(node: n, obj: g.Input(n, 0), val: ops[0].vreg, idx: idx, operand: operand, at: i))
}

// True when instruction `b` is a barrier for store `s`.
BarMatches(f: &helios_ir.MachFunc, b: u32, s: BarStore): bool {
    ops := f.Operands(b)
    ins := f.InstAt(b)
    if ins.op != u16(helios_x64.MopX64.Barrier) || ins.node != s.node || ins.imm != s.operand {
        return false
    }
    if ops.Len() != (if s.idx == helios_ir.NoVreg { 2 } else { 3 }) || ops[0].vreg != s.obj || ops[1].vreg != s.val {
        return false
    }
    store := f.Operands(s.at)
    if store.Len() != 2 || !ops[1].loc.Same(store[0].loc) {
        return false
    }
    return if s.idx == helios_ir.NoVreg {
        store[1].vreg == s.obj && ops[0].loc.Same(store[1].loc)
    } else {
        ops[2].vreg == s.idx
    }
}

/// The first barrier finding, or none. Pairing stays in each node's expansion. A bare initializing store also
/// walks back over its predecessors to distinguish a safepoint from a missing placement proof.
export BarrierCheck(f: &helios_ir.MachFunc, g: &helios_ir.Graph, a: &Arena): layout.CompileError!?BarrierFinding {
    defs := try BarDefs(f, a)
    var seen := a.Slice[bool](f.BlockCount()) else { fail BarOom() }
    var work := List[u32].New(a)
    for bi in 0..f.BlockCount() {
        blk := f.BlockAt(Trunc[u32](bi))
        for k in 0..int(blk.ninsts) {
            i := blk.insts_at + Trunc[u32](k)
            if f.InstAt(i).op == u16(helios_x64.MopX64.Barrier) && !BarHasStore(f, g, i, blk.insts_at + blk.ninsts) {
                return some(BarrierFinding(row: BarrierRow.Ct64Stray, inst: i))
            }
            node := f.InstAt(i).node
            if node != helios_ir.NoNode && int(node) < g.NodeCount() && g.Op(node) == helios_ir.Op.StoreRaw {
                info := helios_x64.MopInfoOfTag(f.InstAt(i).op) else { continue }
                ops := f.Operands(i)
                if info.shape == helios_x64.MopShape.UA && ops.Len() > 0 && f.VregAt(ops[0].vreg).rep.IsReference() {
                    return some(BarrierFinding(row: BarrierRow.Ct61Missing, inst: i))
                }
            }
            s := BarStoreOf(f, g, i) else { continue }
            initializing := (g.NodeAt(s.node).flags & helios_ir.StoreInit) != 0
            if BarHasBarrier(f, i, blk.insts_at, s) {
                if initializing {
                    // The ordinary SATB barrier logs an old word that initialization must not read.
                    return some(BarrierFinding(row: BarrierRow.Br4Placement, inst: i))
                }
                continue
            }
            d := defs[int(s.obj)]
            if !initializing || d == helios_ir.NoMachIndex || f.InstAt(d).op != u16(helios_x64.MopX64.AllocInline) {
                return some(BarrierFinding(row: BarrierRow.Ct61Missing, inst: i))
            }
            seen.Fill(false)
            work.Clear()
            if !(try BarScanBack(f, Trunc[u32](bi), i, d, seen, mut work)) {
                return some(BarrierFinding(row: BarrierRow.Br4Safepoint, inst: i))
            }
            return some(BarrierFinding(row: BarrierRow.Br4Placement, inst: i))
        }
    }
    return none
}

// True when a reference store after barrier `b`, before `end` and any safepoint, is the one it names.
BarHasStore(f: &helios_ir.MachFunc, g: &helios_ir.Graph, b: u32, end: u32): bool {
    var i := b + 1
    for i < end {
        if f.InstAt(i).node != f.InstAt(b).node ||
            (f.InstAt(i).flags & (helios_ir.InstSafepoint | helios_ir.InstCallJs)) != 0 {
            return false
        }
        if s := BarStoreOf(f, g, i) {
            return BarMatches(f, b, s)
        }
        i += 1
    }
    return false
}

// True when a barrier for store `s` at `i` precedes it in its block (from `start`) with no safepoint between.
BarHasBarrier(f: &helios_ir.MachFunc, i: u32, start: u32, s: BarStore): bool {
    var k := i
    for k > start {
        k -= 1
        if BarMatches(f, k, s) {
            return true
        }
        if f.InstAt(k).node != s.node ||
            (f.InstAt(k).flags & (helios_ir.InstSafepoint | helios_ir.InstCallJs)) != 0 {
            return false
        }
    }
    return false
}

// True when every path back from instruction `from` (exclusive) in block `b` reaches the allocation `d` before any
// safepoint (BR4). `seen` marks the blocks queued for a whole scan; the store's own block is scanned from the store
// first, and whole when a path comes back to it around a loop.
BarScanBack(f: &helios_ir.MachFunc, b: u32, from: u32, d: u32, seen: mut []bool, work: mut List[u32]): layout.CompileError!bool {
    if !(try BarScanBlock(f, b, from, d, seen, work)) {
        return false
    }
    for work.Len() > 0 {
        nb := work[work.Len() - 1]
        work.Resize(work.Len() - 1, 0) else { fail BarOom() }
        blk := f.BlockAt(nb)
        if !(try BarScanBlock(f, nb, blk.insts_at + blk.ninsts, d, seen, work)) {
            return false
        }
    }
    return true
}

// Scans block `b` back from instruction `from` (exclusive): true at `d`; false at a safepoint, or at the entry; else
// queues its predecessors not scanned yet.
BarScanBlock(f: &helios_ir.MachFunc, b: u32, from: u32, d: u32, seen: mut []bool, work: mut List[u32]): layout.CompileError!bool {
    blk := f.BlockAt(b)
    var k := from
    for k > blk.insts_at {
        k -= 1
        if k == d {
            return true
        }
        if (f.InstAt(k).flags & (helios_ir.InstSafepoint | helios_ir.InstCallJs)) != 0 {
            return false
        }
    }
    preds := f.Preds(b)
    if preds.Len() == 0 {
        return false
    }
    for e in preds {
        p := f.EdgeAt(e).from
        if !seen[int(p)] {
            seen[int(p)] = true
            work.Push(p) else { fail BarOom() }
        }
    }
    return true
}

/// Runs the barrier rows and fails with `CompileError.Verify` at the first finding.
export BarrierVerify(f: &helios_ir.MachFunc, g: &helios_ir.Graph, a: &Arena): layout.CompileError!void {
    if (try BarrierCheck(f, g, a)).IsSome() {
        fail layout.CompileError.Verify()
    }
}
