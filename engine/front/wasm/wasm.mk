// WebAssembly Core 2.0 + SIMD128 binary decoder, single-pass validator, and immutable module IR.
// Pure safe Mk (zero unsafe); strictly panic-free (G1) on arbitrary input byte slices.

import oct_base.bits

/// Layer witness for workspace dependency checks (`oct_front.wasm`, layer 4).
export Layer(): int {
    return 1 + bits.Layer()
}

/// Decodes a WebAssembly Core 2.0 + SIMD128 binary module into an owned `WasmModule`
/// without running full function-body type validation (header, sections, UTF-8, and counts are checked).
export DecodeModule(alloc: &Alloc, bytes: []u8): WasmError!WasmModule from alloc {
    return try DecodeModuleImpl(alloc, bytes, ValidateOptions.Default())
}

/// Decodes a WebAssembly binary module using explicit feature `opts`.
export DecodeModuleWithOptions(alloc: &Alloc, bytes: []u8, opts: ValidateOptions): WasmError!WasmModule from alloc {
    return try DecodeModuleImpl(alloc, bytes, opts)
}

/// Decodes and validates a WebAssembly Core 2.0 + SIMD128 binary module in one pass,
/// returning an owned validated `WasmModule` or a typed `WasmError`.
export ValidateModule(alloc: &Alloc, bytes: []u8): WasmError!WasmModule from alloc {
    return try ValidateModuleWithOptions(alloc, bytes, ValidateOptions.Default())
}

/// Decodes and validates a WebAssembly binary module using explicit feature `opts`.
export ValidateModuleWithOptions(alloc: &Alloc, bytes: []u8, opts: ValidateOptions): WasmError!WasmModule from alloc {
    var m := try DecodeModuleImpl(alloc, bytes, opts)
    onerr m.Free(alloc)
    try ValidateDecodedImpl(alloc, &m, opts)
    return m
}

/// Validates an already-decoded `WasmModule` against explicit feature `opts`.
export ValidateDecoded(alloc: &Alloc, m: &WasmModule, opts: ValidateOptions): WasmError!void {
    try ValidateDecodedImpl(alloc, m, opts)
}

/// Returns true iff `bytes` is a valid WebAssembly Core 2.0 + SIMD128 binary module (`WebAssembly.validate`).
export ValidateBytes(alloc: &Alloc, bytes: []u8): bool {
    return ValidateBytesWithOptions(alloc, bytes, ValidateOptions.Default())
}

/// Returns true iff `bytes` is a valid WebAssembly binary module under explicit feature `opts`.
export ValidateBytesWithOptions(alloc: &Alloc, bytes: []u8, opts: ValidateOptions): bool {
    var m := ValidateModuleWithOptions(alloc, bytes, opts) else {
        return false
    }
    m.Free(alloc)
    return true
}
