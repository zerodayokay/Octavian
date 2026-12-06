// Why: Provides Linux no-op stubs matching the Windows ETW JIT method-event provider interface.
// What: `EtwProviderGuidStr`, `EtwRegResult`, `EtwRegister`, `EtwWriteMethod`, and `EtwUnregister`.
// How: Preserves the Windows signatures and provider GUID constant while returning no-op success values, as Linux profiling uses perf/jitdump/GDB JIT interfaces.

/// Canonical Octavian JIT ETW provider GUID string (constant parity with Windows).
export const EtwProviderGuidStr: str = "{4F435441-5649-414E-974A-495445545731}"

/// Result of registering the Octavian ETW provider.
export struct EtwRegResult {
    /// True iff registration succeeded (always true no-op on Linux).
    export ok: bool
    /// Non-zero OS `REGHANDLE` on Windows, or 0 on Linux.
    export handle: u64
    /// OS status code (0 on Linux).
    export os_err: i64
}

/// No-op ETW provider registration on Linux.
export EtwRegister(enable_callback: uint): EtwRegResult {
    _ = enable_callback
    return EtwRegResult(ok: true, handle: 0, os_err: 0)
}

/// No-op ETW method event write on Linux.
export EtwWriteMethod(handle: u64, is_load: bool, code_addr: u64, code_size: u32, code_index: u32, name: str): i64 {
    _ = handle
    _ = is_load
    _ = code_addr
    _ = code_size
    _ = code_index
    _ = name
    return 0
}

/// No-op ETW provider unregistration on Linux.
export EtwUnregister(handle: u64): bool {
    _ = handle
    return true
}
