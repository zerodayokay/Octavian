// Why: frame states on live IR nodes must capture every live interpreter register across the inlined chain.
//
// What: BuildRow, BuildFinding, and CheckBuildFrameStates.
//
// How: queries the builder's BuildLiveness at each frame's resume bytecode offset (excluding any pending
// call destination) and verifies no live register maps to NoNode.

import helios
import helios_ir
import layout

/// A verifier row checked over freshly built Helios IR graphs.
export enum BuildRow {
    /// CT4.1: a frame state lists exactly the registers live at its bytecode, excluding the pending one.
    FrameStates
    /// CT11.3: no path from a `TERM` test reaches a handler block.
    Term
    /// J23: no check's (site, kind) is in the ledger the build read.
    Ledger
    /// J24: no write, allocation or call precedes an eager check within its bytecode.
    Eager
}

/// One finding of graph building's rows: the row, and the node and block it is about (`NoNode` or `NoBlock` when
/// none applies).
export struct BuildFinding {
    /// The row that failed.
    export row: BuildRow
    /// The node at fault, or `helios_ir.NoNode`.
    export node: helios_ir.NodeId
    /// The block at fault, or `helios_ir.NoBlock`.
    export block: helios_ir.BlockId
}

// A finding of `row` at node `n` of block `b`.
BldAt(row: BuildRow, n: helios_ir.NodeId, b: helios_ir.BlockId): ?BuildFinding {
    return some(BuildFinding(row: row, node: n, block: b))
}

// The error an exhausted arena becomes.
BldOom(): layout.CompileError {
    return helios_ir.LimitError()
}

/// CT4.1's row: the first live node whose frame state chain has a wrong register set or missing header cell, or
/// none. Each frame state is checked once against `live.LiveBefore` (the builder's live table: O(log(block length)
/// + words)); a frame of a code index `live` does not know is skipped. Scratch in `a`. O(frame states x
/// (log(block length) + registers)).
export CheckBuildFrameStates[L: helios.BuildLiveness](g: &helios_ir.Graph, live: &L, a: &Arena): layout.CompileError!?BuildFinding {
    var done := a.Slice[bool](g.FrameStateCount()) else { fail BldOom() }
    var bits := List[u64].New(a)
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) {
            continue
        }
        var fs := g.NodeAt(n).frame_state
        for fs != helios_ir.NoFrameState && !done[int(fs)] {
            done[int(fs)] = true
            if !try BldFrameComplete(g, live, fs, mut bits) {
                return BldAt(BuildRow.FrameStates, n, g.NodeAt(n).block)
            }
            fs = g.FrameStateAt(fs).parent
        }
    }
    return none
}

// True when a frame state names its header cells and exactly the registers live at its bytecode, less the pending one.
BldFrameComplete[L: helios.BuildLiveness](g: &helios_ir.Graph, live: &L, fs: helios_ir.FrameStateId, bits: mut List[u64]): layout.CompileError!bool {
    st := g.FrameStateAt(fs)
    w := live.LiveWords(st.code)
    if w == 0 {
        return true
    }
    for k in 0..helios_ir.FsRegs {
        if int(st.nvalues) <= k || g.FrameStateValue(fs, k) == helios_ir.NoNode {
            return false
        }
    }
    bits.Clear()
    bits.Resize(w, 0) else { fail BldOom() }
    if !try live.LiveBefore(st.code, st.offset, bits.ItemsMut()) {
        return true
    }
    // Register 0 lives in the header; all other slots must agree with the live table.
    if st.pending == 0 {
        return false
    }
    for slot in helios_ir.FsRegs..int(st.nvalues) {
        r := slot - helios_ir.FsThis
        j := r >> 6
        live_reg := j < w && (bits[j] & (u64(1) << Trunc[u64](r & 63))) != 0 && Trunc[u32](r) != st.pending
        if (g.FrameStateValue(fs, slot) != helios_ir.NoNode) != live_reg {
            return false
        }
    }
    // A live register beyond the stored slots would have no node either.
    assigned := int(st.nvalues) - helios_ir.FsThis
    start := assigned >> 6
    if start < w {
        mask := ~u64(0) << Trunc[u64](assigned & 63)
        for j in start..w {
            var needed := if j == start { bits[j] & mask } else { bits[j] }
            if st.pending != helios_ir.NoReg && int(st.pending) >> 6 == j {
                needed = needed & ~(u64(1) << (st.pending & 63))
            }
            if needed != 0 {
                return false
            }
        }
    }
    return true
}
