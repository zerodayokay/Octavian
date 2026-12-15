// Why: Provides macOS target-parity wrappers for Windows Control Flow Guard and callback unwind-table registration APIs.
// What: `MaxCallTargets`, `RegBadArgs`, `RegOsFailed`, `RegError`, `UnwindTable`, `SetValidCallTargets`, `InstallUnwindCallback`, and `DeleteUnwindTable`.
// How: macOS has no CFG bitmap or dynamic Win64 function-table callbacks, so these wrappers succeed as no-ops with identical signatures.

/// The most call targets one SetValidCallTargets call takes.
export const MaxCallTargets: int = 64

/// The registration wrapper refused its arguments before any OS call (Windows only; never returned here).
export error RegBadArgs

/// The OS refused a registration call (Windows only; never returned here).
export error RegOsFailed(code: i64)

/// The errors of the CFG and unwind registration calls.
export type RegError = RegBadArgs | RegOsFailed

/// One function-table callback registration over a code region; on macOS it records nothing.
export linear struct UnwindTable {
    id: u64
}

/// Does nothing on macOS, which has no CFG.
export SetValidCallTargets(base: u64, len: u64, offsets: []u64, valid: bool): RegError!void {
    _ = base
    _ = len
    _ = offsets
    _ = valid
}

/// Does nothing on macOS; the returned table only pairs with DeleteUnwindTable.
export InstallUnwindCallback(base: u64, len: u64, callback: u64): RegError!UnwindTable {
    _ = len
    _ = callback
    return UnwindTable(id: base)
}

/// Does nothing on macOS but consume the table; always true.
export DeleteUnwindTable(t: UnwindTable): bool {
    UnwindTable(id) := t
    _ = id
    return true
}
