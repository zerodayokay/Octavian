// Why: Helios IR constants must remain restricted to safe primitives, canonical NaNs, and traced public cells.
//
// What: LowRow, LowFinding, LowPublicCells, CheckLowConsts, and LowPrimitiveWord.
//
// How: checks every live constant node against primitive/canonical-NaN rules and verifies ConstIndex32
// entries are both public and listed in const_refs, while confining LowFallbackWord to TaggedEq.

import helios
import helios_ir
import oct_heap.word

/// A lowering verifier row checked over lowered Helios IR.
export enum LowRow {
    /// J5: every constant is of J5's kinds; a public cage index is public and listed in `const_refs`.
    Consts
    /// B3: a call of a host fast entry is a safepoint exactly when its descriptor says it may collect or run
    /// script.
    HostCalls
}

/// One finding of the lowering's rows: the row and the node at fault.
export struct LowFinding {
    /// The row that failed.
    export row: LowRow
    /// The node at fault.
    export node: helios_ir.NodeId
    /// Its block.
    export block: helios_ir.BlockId
}

/// Reports whether a cage index names a public cell at compile time.
/// Production adapters read the cell header; tests may provide a mock.
export interface LowPublicCells {
    /// True when cage index `index` names a public cell.
    IsPublic(&self, index: u32): bool
}

// A finding of `row` at node `n`.
LowAt(g: &helios_ir.Graph, row: LowRow, n: helios_ir.NodeId): ?LowFinding {
    return some(LowFinding(row: row, node: n, block: g.NodeAt(n).block))
}

/// J5's row: the first live constant node not of J5's kinds, or the first node or frame state that takes the Fallback
/// word other than as the operand of a `TaggedEq` (so it never reaches a register or an exit's recipe), or none.
/// `const_refs` is the code object's constant-reference list. O(nodes x const_refs + operands + frame-state entries);
/// the list is short (one entry per public object a compile embeds).
export CheckLowConsts[P: LowPublicCells](g: &helios_ir.Graph, const_refs: []u32, cells: &P): ?LowFinding {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) {
            continue
        }
        imm := g.NodeAt(n).imm
        ok := match g.Op(n) {
            // OCT: the Fallback answer word, which a runtime call's result is compared with (`helios`
            // `LowEmitCall`), is an engine constant, neither agent-private nor realm-specific.
            .ConstTagged { LowPrimitiveWord(imm) || imm == helios.LowFallbackWord }
            .ConstFloat64 { LowCanonicalDouble(imm) }
            .ConstIndex32 { LowListed(const_refs, Trunc[u32](imm)) && cells.IsPublic(Trunc[u32](imm)) }
            .TaggedEq { true }
            _ { !LowTakesFallback(g, n) }
        }
        if !ok {
            return LowAt(g, LowRow.Consts, n)
        }
    }
    for f in 0..g.FrameStateCount() {
        fs := Trunc[u32](f)
        for k in 0..int(g.FrameStateAt(fs).nvalues) {
            v := g.FrameStateValue(fs, k)
            if LowIsFallback(g, v) {
                return LowAt(g, LowRow.Consts, v)
            }
        }
    }
    return none
}

// True when an operand of `n` is the Fallback word.
LowTakesFallback(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    for k in 0..g.InputCount(n) {
        if LowIsFallback(g, g.Input(n, k)) {
            return true
        }
    }
    return false
}

// True when `v` is a `ConstTagged` of the Fallback word.
LowIsFallback(g: &helios_ir.Graph, v: helios_ir.NodeId): bool {
    return v != helios_ir.NoNode && g.Op(v) == helios_ir.Op.ConstTagged && g.NodeAt(v).imm == helios.LowFallbackWord
}

/// True when value word `w` is a primitive J5 admits as an immediate: an int32 word, a double word (canonical when a
/// NaN), or a special (`undefined`, `null`, the booleans, the hole and the frame's markers). Never a reference
/// word (a cage index of any object, public ones going through `ConstIndex32`) or a sentinel.
export LowPrimitiveWord(w: u64): bool {
    return word.IsInt32(w) || word.IsSpecial(w) || word.IsValidBoxedDouble(w)
}

// True when double bits `bits` are not a NaN, or are one of the two canonical NaNs (the constant folder makes the
// positive one).
LowCanonicalDouble(bits: u64): bool {
    x := f64.FromBits(bits)
    return x == x || word.IsCanonicalNaN(bits)
}

// True when `idx` is in `refs`.
LowListed(refs: []u32, idx: u32): bool {
    for r in refs {
        if r == idx {
            return true
        }
    }
    return false
}
