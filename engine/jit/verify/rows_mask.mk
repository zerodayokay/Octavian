// Why: data-cage and element accesses in Helios IR must consume masked offsets and clamped indices.
//
// What: J35Kind, J35Finding, CheckJ35, and VerifyJ35.
//
// How: strips Copy and Refine wrappers and verifies typed-array/atomic/vector offsets come from
// CageMask, DataAddr offsets come from CageMask, and element/typed-array indices come from IndexClamp.

import helios
import helios_ir
import layout

/// What a J35 finding is about.
export enum J35Kind {
    /// A data-cage offset without its `CageMask`.
    Offset
    /// A data-cage or elements index without its `IndexClamp`.
    Index
}

/// One J35 finding: the access and which of its operands lacks the Cage's node.
export struct J35Finding {
    /// The access.
    export node: helios_ir.NodeId
    /// The offset or the index.
    export kind: J35Kind
}

// True when operand `i` of `n`, renamed through `Copy` and `Refine`, is a node of op `op` (`via`, when not `Copy`,
// is a conversion allowed in between).
RngMasked(g: &helios_ir.Graph, n: helios_ir.NodeId, i: int, op: helios_ir.Op, via: helios_ir.Op): bool {
    if i < 0 || g.InputCount(n) <= i {
        return false
    }
    var x := helios.IvStrip(g, g.Input(n, i))
    if x == helios_ir.NoNode || int(x) >= g.NodeCount() || !helios_ir.IsLiveNode(g, x) {
        return false
    }
    if via != helios_ir.Op.Copy && g.Op(x) == via {
        if g.InputCount(x) == 0 {
            return false
        }
        x = helios.IvStrip(g, g.Input(x, 0))
        if x == helios_ir.NoNode || int(x) >= g.NodeCount() || !helios_ir.IsLiveNode(g, x) {
            return false
        }
    }
    return g.Op(x) == op
}

/// The first live access of `g` (by id) without its mask or clamp (see the file comment), or none. O(nodes).
export CheckJ35(g: &helios_ir.Graph): ?J35Finding {
    mask := helios_ir.Op.CageMask
    clamp := helios_ir.Op.IndexClamp
    plain := helios_ir.Op.Copy
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) {
            continue
        }
        match g.Op(n) {
            .LoadTypedArray | .StoreTypedArray | .Atomic | .VecLoad | .VecStore {
                if !RngMasked(g, n, 0, mask, plain) {
                    return some(J35Finding(node: n, kind: J35Kind.Offset))
                }
                if !RngMasked(g, n, 1, clamp, plain) {
                    return some(J35Finding(node: n, kind: J35Kind.Index))
                }
            }
            .DataAddr {
                if !RngMasked(g, n, 0, mask, plain) {
                    return some(J35Finding(node: n, kind: J35Kind.Offset))
                }
            }
            .LoadElement | .StoreElement {
                if !RngMasked(g, n, 1, clamp, helios_ir.Op.Word64ToInt32) {
                    return some(J35Finding(node: n, kind: J35Kind.Index))
                }
            }
            _ {}
        }
    }
    return none
}

/// Runs J35's row and fails with `CompileError.Verify` at its first finding.
export VerifyJ35(g: &helios_ir.Graph): layout.CompileError!void {
    if CheckJ35(g).IsSome() {
        fail layout.CompileError.Verify()
    }
}
