import oct_platform.native

/// An installed UnwindTable dropped without DeleteUnwindTable must be refused, so no registration outlives its code
/// region (CT8.9; L4-05).
export BadDroppedUnwindTable(base: u64): bool {
    t := native.InstallUnwindCallback(base, 65536, base) else {
        return false
    }
    _ = t
    return true
}
