// Why: host fast-path calls must be marked as safepoints iff their descriptor allows GC or script execution.
//
// What: CheckLowHostCalls.
//
// How: matches each live CallHost node against the LowSource descriptor flags for collect or script
// and reports LowRow.HostCalls on any mismatch.

import helios
import helios_ir

/// B3's row: the first live host fast call whose safepoint disagrees with its descriptor, or that names a host entry
/// the source has no descriptor for; or none. O(nodes).
export CheckLowHostCalls[S: helios.LowSource](g: &helios_ir.Graph, src: &S): ?LowFinding {
    may := helios_ir.CallMayCollect | helios_ir.CallMayRunScript
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) || g.Op(n) != helios_ir.Op.CallFast || !helios.LowIsHostEntry(g.NodeAt(n).imm) {
            continue
        }
        d := src.HostEntry(Trunc[u32](g.NodeAt(n).imm & 0xFFFF_FFFF)) else { return LowAt(g, LowRow.HostCalls, n) }
        if g.IsSafepoint(n) != ((d.flags & may) != 0) {
            return LowAt(g, LowRow.HostCalls, n)
        }
    }
    return none
}
