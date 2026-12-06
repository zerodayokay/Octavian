// Why: compiled code validation must read committed dependency state with acquire ordering and roll back cleanly if edge registration fails.
// What: DepTable.ReadCommittedDep, AssumptionTable.ValidateCommittedRealmLeaf, AssumptionTable.ValidatePendingNoDebugLeaf, and AssumptionTable.BreakCommittedRealmCell.
// How: pairs Acquire fences with release publication of dependency bytes and rolls back linked dependency edges on allocation failure so code never validates against missing assumptions.

import oct_platform.vm
import std.atomic

/// An exact acquire read of a committed dependency byte (CT12.2, J38). An uncommitted index must not alias a byte.
export DepTable.ReadCommittedDep(&self, code_index: u32): ?u8 {
    if code_index >= self.CommittedLen() {
        return none
    }
    state := self.Get(code_index)
    // Acquire pairs with the release fence before the byte store.
    atomic.Fence(atomic.Acquire)
    return some(state)
}

DepTable.PublishDep(&self, code_index: u32, state: u8): bool {
    // Release pairs with the acquire fence after the byte load.
    atomic.Fence(atomic.Release)
    return self.Set(code_index, state)
}

/// Single-table leaf validation for a live code object whose complete dependency set belongs to this realm's table.
/// The caller holds the issuing cluster's code lock from lookup of the exact code object and its realm through
/// publication. Every writer to the matching tables and lists must use that lock.
/// It must supply the complete set of stamps for that live object's assumptions (duplicates allowed), not cell numbers
/// sampled during validation. The caller establishes code-object identity, index reset at reuse and no fast-path
/// edges. This leaf does not grow the table, validate an edges closure or admit native entry.
/// True only for a new UNVALIDATED -> VALID transition. An already VALID byte is not evidence about the supplied list.
export AssumptionTable.ValidateCommittedRealmLeaf(
    mut self,
    deps: &DepTable,
    code_index: u32,
    realm_id: u32,
    stamps: []u64,
): vm.Error!bool {
    return try self.ValidateRealmLeaf(deps, code_index, realm_id, stamps, true)
}

/// Registers the sole stamped cluster NoDebug cell of a pending diagnostic Helios object.
/// The caller holds the issuing code lock and owns the exact unpublished object and its realm target.
/// Failure leaves the realm byte as it was, including stale stamp and partial registration rollback.
export AssumptionTable.ValidatePendingNoDebugLeaf(mut self, deps: &DepTable, code_index: u32, realm_id: u32,
    stamp: u64): vm.Error!bool {
    if Trunc[u32](stamp) < DynamicCellBase {
        return false
    }
    return try self.ValidateRealmLeaf(deps, code_index, realm_id, [stamp][..], false)
}

AssumptionTable.ValidateRealmLeaf(mut self, deps: &DepTable, code_index: u32, realm_id: u32,
    stamps: []u64, const invalidate_refusal: bool): vm.Error!bool {
    state := deps.ReadCommittedDep(code_index) else { return false }
    if state != DepUnvalidated {
        return false
    }
    for stamp in stamps {
        if !self.IsValidStamp(stamp) {
            if invalidate_refusal {
                _ = deps.PublishDep(code_index, DepInvalid)
            }
            return false
        }
    }
    onerr {
        if invalidate_refusal {
            _ = deps.PublishDep(code_index, DepInvalid)
        }
    }
    if stamps.Len() == 0 {
        return deps.PublishDep(code_index, DepValid)
    }
    old_len := self.edges_len
    // An edge link stores its index plus one, with zero reserved for the end of the list.
    if stamps.Len() > Cast[int](MaxDepEdges -% old_len) + Cast[int](self.free_edges_len) {
        fail OutOfMemory
    }
    old_head: ?u32 = self.code_heads.Get(code_index)
    // Reserve the list head before AddDependent links any cell. Once this key exists, updating it cannot allocate.
    _ = try self.code_heads.Ensure(code_index, 0)
    onerr self.RollbackRealmLeaf(code_index, old_head, old_len)
    for stamp in stamps {
        if !(try self.AddDependent(Trunc[u32](stamp), code_index, realm_id)) {
            self.RollbackRealmLeaf(code_index, old_head, old_len)
            if invalidate_refusal {
                _ = deps.PublishDep(code_index, DepInvalid)
            }
            return false
        }
    }
    if !deps.PublishDep(code_index, DepValid) {
        self.RollbackRealmLeaf(code_index, old_head, old_len)
        return false
    }
    return true
}

AssumptionTable.RollbackRealmLeaf(mut self, code_index: u32, old_head: ?u32, old_len: u32) {
    var cur := self.code_heads.Get(code_index) else { u32(0) }
    stop := old_head else { u32(0) }
    for cur != stop {
        idx := cur -% 1
        cur = self.edges.Get(idx).next_in_code
        self.UnlinkFromCell(idx)
        if idx < old_len {
            // AddDependent popped this slot from the free list. Restoring it in reverse order fits its old capacity.
            self.PushFreeEdge(idx) else {}
        }
    }
    self.edges_len = old_len
    if old := old_head {
        _ = self.code_heads.SetExisting(code_index, old)
    } else {
        _ = self.code_heads.Remove(code_index)
    }
}

view struct DepRealmReleaseRouter {
    realm: u32
    deps: &DepTable
}

impl DepRouter for DepRealmReleaseRouter {
    MarkInvalid(&self, realm_id: u32, code_index: u32) {
        if realm_id == self.realm {
            _ = self.deps.PublishDep(code_index, DepInvalid)
        }
    }
}

/// Breaks the stamped realm cell under the cluster code lock and release-publishes its invalidations to that realm only.
/// The caller holds that lock from its lookup of the same realm and tables used to register the dependents.
export AssumptionTable.BreakCommittedRealmCell(
    mut self,
    deps: &DepTable,
    realm_id: u32,
    stamp: u64,
    current_epoch: u64,
): bool {
    if !self.IsValidStamp(stamp) {
        return false
    }
    router := DepRealmReleaseRouter(realm: realm_id, deps: deps)
    return self.InvalidateCell(Trunc[u32](stamp), &router, current_epoch)
}
