import oct_platform.vm

/// Reclaim cannot retake the area lock held by a prepared map.
export ReclaimBeforeCancel(g: vm.CodeSpaceGuard, snap: &vm.CodeMapSnapshot, mark: vm.SnapshotMark) {
    var guard := g
    defer guard.Unlock()
    pending := guard.PrepareMap(snap) else { return }
    guard.Reclaim(mark)
    pending.Cancel()
}
