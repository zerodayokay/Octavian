// The direct 3-argument C-ABI leaves a `CallFast` host entry names (`W3B`'s RegExp leaf and 's builtin
// leaves): the leaf a host entry id calls, `(cx, callee, this, arg0)` in the C-ABI argument registers with no stack
// staging, through its cluster-table relocation.

import helios

/// Cluster-table relocation id: direct `String(int32)` C-ABI leaf, the callee pinned by the site's
/// `CheckFunction`.
export const HeliosClusterInt32String: u32 = 20

/// The cluster-table relocation id of host entry `host_idx`'s direct 3-argument leaf, or 0 when it has none.
export PipeDirectLeafId(host_idx: u32): u32 {
    if host_idx == helios.LowHostRegExpDirect {
        return HeliosClusterRegExpDirect
    }
    if host_idx == helios.LowHostBuiltinDirect {
        return HeliosClusterBuiltinDirect
    }
    if host_idx == helios.LowHostInt32String {
        return HeliosClusterInt32String
    }
    return 0
}

/// True for a builtin leaf's host entry id, which names no host-table entry: with another input count than three it
/// fails closed.
export PipeIsBuiltinLeaf(host_idx: u32): bool {
    return host_idx == helios.LowHostBuiltinDirect || host_idx == helios.LowHostInt32String
}
