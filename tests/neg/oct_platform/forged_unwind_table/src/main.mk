import oct_platform.native

/// An UnwindTable built outside oct_platform.native must be refused, so RtlDeleteFunctionTable is given only a table
/// the module installed (L4-05; 07 10.4).
export BadForgedUnwindTable(): bool {
    return native.DeleteUnwindTable(native.UnwindTable(id: 0x1_0000_0003))
}
