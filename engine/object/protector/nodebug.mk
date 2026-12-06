// Why: diagnostic compilation tests need an isolated cluster validity backing and separate realm dependency table.
// What: StagedClusterNoDebug with New, State, Register, Break, and Release.
// How: allocates a private AssumptionTable and DepTable pair unattached to any live RealmRecord so invalidation and rollback paths can be exercised in isolation.

import oct_platform.vm

/// The private stage's cluster validity storage and its sole, separate staged realm's dependency table.
/// Neither backing is shared with a live cluster or a `RealmRecord`.
export linear view struct StagedClusterNoDebug {
    assumptions: AssumptionTable
    stamp: u64
    deps: DepTable
    realm_id: u32
    code_index: u32
}

/// Creates the stage's own dependency table, with an explicitly committed bound, and its real dynamic cell.
/// The caller owns the unpublished index. No external dependency writer can address this backing.
export StagedClusterNoDebug.New(a: &Arena, realm_id: u32, code_index: u32,
    max_entries: u32, committed_entries: u32): vm.Error!StagedClusterNoDebug from a {
    if realm_id == 0xFFFF_FFFF || code_index >= committed_entries {
        fail vm.RangeError
    }
    deps := try DepTable.New(max_entries, committed_entries)
    onerr deps.Release()
    var assumptions := try AssumptionTable.New(a, 2 * DynamicCellBase, 2 * DynamicCellBase)
    onerr assumptions.Release()
    id := try assumptions.AllocCell()
    stamp := assumptions.Stamp(id)
    return StagedClusterNoDebug(assumptions: assumptions, stamp: stamp, deps: deps, realm_id: realm_id, code_index: code_index)
}

/// Reads only this stage's exact committed dependency byte.
export StagedClusterNoDebug.State(&self): ?u8 {
    return self.deps.ReadCommittedDep(self.code_index)
}

/// Lists the exact realm and index on the current cluster cell before release-publishing VALID.
export StagedClusterNoDebug.Register(mut self): vm.Error!bool {
    index := self.code_index
    if (self.State() else { DepInvalid }) != DepUnvalidated {
        return false
    }
    if !self.assumptions.IsValidStamp(self.stamp) {
        _ = self.deps.PublishDep(index, DepInvalid)
        return false
    }
    onerr {
        _ = self.deps.PublishDep(index, DepInvalid)
    }
    old_len := self.assumptions.edges_len
    // The private table has just this registration; reserve its list head before linking the cell.
    _ = try self.assumptions.code_heads.Ensure(index, 0)
    onerr self.assumptions.RollbackRealmLeaf(index, none, old_len)
    if !(try self.assumptions.AddDependent(Trunc[u32](self.stamp), index, self.realm_id)) {
        self.assumptions.RollbackRealmLeaf(index, none, old_len)
        _ = self.deps.PublishDep(index, DepInvalid)
        return false
    }
    if !self.deps.PublishDep(index, DepValid) {
        self.assumptions.RollbackRealmLeaf(index, none, old_len)
        return false
    }
    return true
}

/// Breaks the exact cluster cell and release-publishes INVALID to its recorded realm dependent.
export StagedClusterNoDebug.Break(mut self, current_epoch: u64): bool {
    if !self.assumptions.IsValidStamp(self.stamp) {
        return false
    }
    router := DepRealmReleaseRouter(realm: self.realm_id, deps: &self.deps)
    return self.assumptions.InvalidateCell(Trunc[u32](self.stamp), &router, current_epoch)
}

/// Ends all lists and both private backings before the caller may cancel the slot.
/// Also marks the byte INVALID if there was never a registration to route.
export StagedClusterNoDebug.Release(self, current_epoch: u64): bool {
    var owner := self
    _ = owner.Break(current_epoch)
    StagedClusterNoDebug(assumptions: assumptions, stamp: _, deps: deps, realm_id: _, code_index: index) := owner
    invalidated := deps.PublishDep(index, DepInvalid)
    assumptions.Release()
    deps.Release()
    return invalidated
}
