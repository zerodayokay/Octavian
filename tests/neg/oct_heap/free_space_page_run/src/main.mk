import oct_heap.trusted
import oct_platform.vm

/// The space's free is the pool's, one level down: a stale run copy would decommit the pages of whatever run took them
/// next, a cluster slab of live verified images among them, so safe code cannot call it (verify-cap review V10; E0204).
export FreeStaleCopy(ts: mut trusted.TrustedSpace, table: &vm.ReservationTable, stale: trusted.PageRun): bool {
    ts.FreePages(table, stale) else {
        return false
    }
    return true
}
