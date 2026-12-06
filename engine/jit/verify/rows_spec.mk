// Why: speculative checks must respect the cluster ledger and execute eagerly before bytecode side effects.
//
// What: CheckBuildLedger, CheckBuildEager, and CheckPeaEager.
//
// How: verifies no check matches a prior ledger failure and checks eager checks are preceded within
// their bytecode's node/block range by no Write, Alloc, or Call effect (exempting PEA materializations).

import helios
import helios_ir
import layout

/// J23's row: the first live check (a node of effect `Check`, an `Exit` among them, `TierUp` apart) whose site and
/// kind the ledger `ledger` holds, or none. O(nodes x log sites).
export CheckBuildLedger(g: &helios_ir.Graph, ledger: []helios.BuildSiteLedger): ?BuildFinding {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) {
            continue
        }
        nd := g.NodeAt(n)
        if nd.effect != helios_ir.Effect.Check || nd.check == helios_ir.CheckKind.TierUp {
            continue
        }
        s := g.SiteOf(n)
        if (helios.BuildLedgerAt(ledger, s.code, s.offset) & helios.BuildLedgerBit(nd.check)) != 0 {
            return BldAt(BuildRow.Ledger, n, nd.block)
        }
    }
    return none
}

/// J24's row: the first eager check preceded within its bytecode by a node of effect `Write`, `Alloc` or `Call`,
/// walking back from the check through its block and, while the walk stays in blocks the bytecode made, their
/// predecessors; or none. A check is eager when its frame state has no pending register and the check was made
/// while lowering the bytecode its frame state resumes at (`marks`). Scratch in `a`. O(checks x nodes of their
/// bytecodes).
export CheckBuildEager(g: &helios_ir.Graph, marks: []helios.BuildMark, a: &Arena): layout.CompileError!?BuildFinding {
    return try CheckPeaEager(g, marks, helios_ir.NoInputs, 0, a)
}

/// The same J24 walk after escape analysis, with the proof from `PeaPass.Materializations` and the layout's
/// elements-store offset. Missing proof is strict, as in `CheckBuildEager`.
export CheckPeaEager(g: &helios_ir.Graph, marks: []helios.BuildMark, owner: []helios_ir.NodeId, elements_off: u64, a: &Arena): layout.CompileError!?BuildFinding {
    var sorted := a.Slice[helios.BuildMark](marks.Len()) else { fail BldOom() }
    for i, m in marks {
        sorted[i] = m
    }
    sorted.Sort(fn(x: &helios.BuildMark, y: &helios.BuildMark): bool { return x.code < y.code || (x.code == y.code && x.pc < y.pc) })
    for i, m in sorted {
        if int(m.first_node) > g.NodeCount() || int(m.first_block) > g.BlockCount() || (i > 0 && sorted[i - 1].code == m.code && sorted[i - 1].pc == m.pc) {
            fail layout.CompileError.Verify()
        }
    }
    if owner.Len() > g.NodeCount() {
        fail layout.CompileError.Verify()
    }
    pos := try BldPositions(g, owner, a)
    var stamp := a.Slice[u32](g.BlockCount()) else { fail BldOom() }
    var work := List[helios_ir.BlockId].New(a)
    var search: u32 = 0
    for i in 0..g.NodeCount() {
        c := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, c) || g.IsFloating(c) || g.NodeAt(c).effect != helios_ir.Effect.Check {
            continue
        }
        fs := g.NodeAt(c).frame_state
        if fs == helios_ir.NoFrameState || int(fs) >= g.FrameStateCount() {
            fail layout.CompileError.Verify()
        }
        st := g.FrameStateAt(fs)
        if st.pending != helios_ir.NoReg {
            continue
        }
        m := BldMarkOf(sorted[..], st.code, st.offset) else { continue }
        if c < m.first_node {
            continue
        }
        search += 1
        if try BldEffectBefore(g, c, &m, owner, pos, elements_off, stamp, search, mut work) {
            return BldAt(BuildRow.Eager, c, g.NodeAt(c).block)
        }
    }
    return none
}

// The mark of (`code`, `pc`) in `marks` (sorted by code, then pc), or none. O(log n).
BldMarkOf(marks: []helios.BuildMark, code: u32, pc: u32): ?helios.BuildMark {
    var lo := 0
    var hi := marks.Len()
    for lo < hi {
        mid := lo + (hi - lo) / 2
        e := marks[mid]
        if e.code < code || (e.code == code && e.pc < pc) {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    if lo < marks.Len() && marks[lo].code == code && marks[lo].pc == pc {
        return some(marks[lo])
    }
    return none
}

// True when a node of effect `Write`, `Alloc` or `Call` and of the bytecode `m` precedes check `c`: before it in
// its block, or in a predecessor reached through blocks the bytecode made.
BldEffectBefore(g: &helios_ir.Graph, c: helios_ir.NodeId, m: &helios.BuildMark, owner: []helios_ir.NodeId, pos: []u32, elements_off: u64, stamp: mut []u32, search: u32, work: mut List[helios_ir.BlockId]): layout.CompileError!bool {
    var n := g.Prev(c)
    for n != helios_ir.NoNode && n >= m.first_node {
        if BldVisible(g, n, owner, pos, elements_off) {
            return true
        }
        n = g.Prev(n)
    }
    b := g.NodeAt(c).block
    if n != helios_ir.NoNode || b < m.first_block {
        // The walk met a node of an earlier bytecode, or the block the bytecode began in.
        return false
    }
    work.Clear()
    stamp[int(b)] = search
    for p in g.Preds(b) {
        work.Push(p) else { fail BldOom() }
    }
    for work.Len() > 0 {
        p := work.Pop() else { break }
        if stamp[int(p)] == search {
            continue
        }
        stamp[int(p)] = search
        var x := g.First(p)
        for x != helios_ir.NoNode {
            if x >= m.first_node && BldVisible(g, x, owner, pos, elements_off) {
                return true
            }
            x = g.Next(x)
        }
        if p >= m.first_block {
            for q in g.Preds(p) {
                work.Push(q) else { fail BldOom() }
            }
        }
    }
    return false
}

// Actual list positions, not node ids (a pass may move a node without changing its id). Builder checks
// have no materialization marks and need no positions.
BldPositions(g: &helios_ir.Graph, owner: []helios_ir.NodeId, a: &Arena): layout.CompileError![]u32 from a {
    var pos := a.Slice[u32](if owner.Len() == 0 { 0 } else { g.NodeCount() }) else { fail BldOom() }
    if owner.Len() != 0 {
        pos.Fill(0)
        for bi in 0..g.BlockCount() {
            var n := g.First(Trunc[u32](bi))
            var k: u32 = 1
            for n != helios_ir.NoNode {
                pos[int(n)] = k
                k += 1
                n = g.Next(n)
            }
        }
    }
    return pos[..]
}

// True when `n` has an effect re-executing its bytecode would repeat: a write, an allocation or a call (J24).
BldVisible(g: &helios_ir.Graph, n: helios_ir.NodeId, owner: []helios_ir.NodeId, pos: []u32, elements_off: u64): bool {
    e := g.NodeAt(n).effect
    if e == helios_ir.Effect.Call {
        return true
    }
    if e != helios_ir.Effect.Write && e != helios_ir.Effect.Alloc {
        return false
    }
    if int(n) >= owner.Len() {
        return true
    }
    m := owner[int(n)]
    if !BldMarkedAllocation(g, m, owner) {
        return true
    }
    if pos[int(m)] == 0 {
        return true
    }
    if e == helios_ir.Effect.Alloc {
        return m != n
    }
    op := g.Op(n)
    material := g.Op(m)
    if (op != helios_ir.Op.StoreField || material != helios_ir.Op.AllocObject) && (op != helios_ir.Op.StoreElement || material != helios_ir.Op.AllocArray) {
        return true
    }
    // PEA emits initializers and cycle links after the allocation in its own block.
    b := g.NodeAt(n).block
    if g.NodeAt(m).block != b || pos[int(m)] >= pos[int(n)] || PeaStoredObject(g, n, elements_off) != m {
        return true
    }
    if op == helios_ir.Op.StoreElement {
        load := g.Input(n, 0)
        return g.NodeAt(load).block != b || pos[int(load)] <= pos[int(m)] || pos[int(load)] >= pos[int(n)] || g.NodeAt(m).imm != g.NodeAt(n).imm
    }
    return false
}

// Only the three allocation ops PEA emits may carry a self mark.
BldMarkedAllocation(g: &helios_ir.Graph, m: helios_ir.NodeId, owner: []helios_ir.NodeId): bool {
    if int(m) >= owner.Len() || owner[int(m)] != m || !helios_ir.IsLiveNode(g, m) {
        return false
    }
    if g.NodeAt(m).effect != helios_ir.Effect.Alloc {
        return false
    }
    op := g.Op(m)
    return op == helios_ir.Op.AllocObject || op == helios_ir.Op.AllocArray || op == helios_ir.Op.AllocArguments
}
