// Why: Provides Linux target-parity wrappers for Windows Control Flow Guard and callback unwind-table registration APIs.
// What: `MaxCallTargets`, `RegBadArgs`, `RegOsFailed`, `RegError`, `UnwindTable`, `SetValidCallTargets`, `InstallUnwindCallback`, and `DeleteUnwindTable`.
// How: Linux has no CFG bitmap or dynamic Win64 function-table callbacks (ELF `.eh_frame` registration runs via `std.vm.CodeRegion.RegisterUnwind`), so these wrappers succeed as no-ops with identical signatures.

/// The most call targets one SetValidCallTargets call takes (Windows's on-stack array bound; kept equal here).
export const MaxCallTargets: int = 64

/// The registration wrapper refused its arguments before any OS call (Windows only; never returned here).
export error RegBadArgs

/// The OS refused a registration call (Windows only; never returned here).
export error RegOsFailed(code: i64)

/// The errors of the CFG and unwind registration calls.
export type RegError = RegBadArgs | RegOsFailed

/// One function-table callback registration over a code region; on Linux it records nothing.
export linear struct UnwindTable {
    id: u64
}

/// Does nothing on Linux, which has no CFG.
/// Only `oct_jit.rt` may call this outside a test block.
export SetValidCallTargets(base: u64, len: u64, offsets: []u64, valid: bool): RegError!void {
    _ = base
    _ = len
    _ = offsets
    _ = valid
}

/// Does nothing on Linux, which has no dynamic function tables; the returned table only pairs with
/// DeleteUnwindTable as on Windows.
/// Only `oct_jit.rt` may call this outside a test block.
export InstallUnwindCallback(base: u64, len: u64, callback: u64): RegError!UnwindTable {
    _ = len
    _ = callback
    return UnwindTable(id: base)
}

/// Does nothing on Linux but consume the table; always true.
/// Only `oct_jit.rt` may call this outside a test block.
export DeleteUnwindTable(t: UnwindTable): bool {
    UnwindTable(id) := t
    _ = id
    return true
}
