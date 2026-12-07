import std.raw

// Centralized, tightly audited low-level memory primitives for `oct_heap.cage` (`L-570`, `C9`, `HV4`).
// Every function is module-private; callers establish object-cage HV4/usable bounds or data-cage C9 masking
// and tail-guard bounds before invoking these helpers.

// Writes a `Plain`, `AlignOf[T]`-aligned value into committed writable object-cage memory at `addr`.
CageWrite[T: Plain](addr: uint, val: T) {
    unsafe "invariant: [addr, addr + SizeOf[T]()) lies in committed writable usable cage memory aligned to AlignOf[T](); established by: caller HV4/CellFieldAddr or usable-cage bounds check" {
        raw.Write[T](raw.FromAddr[T](addr), val)
    }
}

// Loads a 1-, 2-, 4-, or 8-byte little-endian integer at arbitrary alignment from data-cage, object-cage, or
// checked WasmLinearRegion memory at `addr` (C9, L-677). Callers pass a constant width so LLVM folds the dispatch.
CageReadData(addr: uint, width: int): u64 {
    unsafe "invariant: [addr, addr + width) lies in this live Cage's usable object/data cage (or ends inside the 64 KiB data-cage tail guard, faulting cleanly to status 71 on guard/uncommitted pages, SX28) or in a live WasmLinearRegion's committed byte_len; established by: caller DataAddr mask, usable-cage bounds check, or WasmLinearRegion.CheckedAddr" {
        return match width {
            1 { u64(raw.Read[u8](raw.FromAddr[u8](addr))) }
            2 { u64(raw.ReadUnaligned[u16](raw.FromAddr[u16](addr))) }
            4 { u64(raw.ReadUnaligned[u32](raw.FromAddr[u32](addr))) }
            8 { raw.ReadUnaligned[u64](raw.FromAddr[u64](addr)) }
            _ { 0 }
        }
    }
}

// Stores a 1-, 2-, 4-, or 8-byte little-endian integer at arbitrary alignment into data-cage or WasmLinearRegion memory at `addr` (C9, L-677).
CageWriteData(addr: uint, width: int, val: u64) {
    unsafe "invariant: [addr, addr + width) lies in this live Cage's usable data cage (or ends inside the 64 KiB tail guard, faulting cleanly to status 71 on guard/uncommitted pages, SX28) or in a live WasmLinearRegion's committed writable byte_len; established by: caller DataAddr mask or WasmLinearRegion.CheckedAddr" {
        match width {
            1 { raw.Write[u8](raw.FromAddr[u8](addr), Trunc[u8](val)) }
            2 { raw.WriteUnaligned[u16](raw.FromAddr[u16](addr), Trunc[u16](val)) }
            4 { raw.WriteUnaligned[u32](raw.FromAddr[u32](addr), Trunc[u32](val)) }
            8 { raw.WriteUnaligned[u64](raw.FromAddr[u64](addr), val) }
            _ {}
        }
    }
}

// Borrows a typed (typically atomic) field at aligned `addr` inside `c`, anchored to `c`'s lifetime.
CageFieldRef[T](c: &Cage, addr: uint): &T from c {
    _ = c
    unsafe "invariant: [addr, addr + SizeOf[T]()) is AlignOf[T]()-aligned inside committed usable object-cage memory of this live Cage; established by: caller HV4 and non-wrapping CellFieldAddr bounds and alignment checks" {
        return &*raw.FromAddr[T](addr)
    }
}

// Overlap-safe byte copy (`memmove`) of `n` bytes from `src` to `dst` inside bounded cage, WasmLinearRegion, or slice ranges.
CageMoveBytes(dst: uint, src: uint, n: int) {
    if n <= 0 {
        return
    }
    unsafe "invariant: [dst, dst + n) is writable and [src, src + n) is readable inside this live Cage's usable data cage, a live WasmLinearRegion's committed byte_len, or a caller-borrowed slice, and Move tolerates overlap; established by: caller DataRange or WasmLinearRegion.CheckedAddr bounds and slice borrows" {
        raw.Move[u8](raw.FromAddr[u8](dst), raw.FromAddr[u8](src), n)
    }
}

// Fills `n` bytes at `dst` inside the usable data cage or a live WasmLinearRegion with `b`.
CageFillBytes(dst: uint, b: u8, n: int) {
    if n <= 0 {
        return
    }
    unsafe "invariant: [dst, dst + n) lies in this live Cage's usable data cage or in a live WasmLinearRegion's committed writable byte_len; established by: caller DataRange bound against d_usable or WasmLinearRegion.CheckedAddr" {
        raw.Fill(raw.FromAddr[u8](dst), b, n)
    }
}
