import oct_platform.vm

/// A prepared map holds the guard's loan through its final release store.
export UnlockBeforeFinish(g: vm.CodeSpaceGuard, snap: &vm.CodeMapSnapshot) {
    var guard := g
    pending := guard.PrepareMap(snap) else {
        guard.Unlock()
        return
    }
    guard.Unlock()
    _ = pending.Finish()
}
