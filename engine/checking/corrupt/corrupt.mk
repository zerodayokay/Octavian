// Why: cage fault-tolerance tests need deterministic, logged corruption injection and integrity checks.
// What: CorruptSentinel, CorruptClass (K1..K7), AllClasses, CorruptConfig, CorruptRng, CorruptWrite, CorruptLog, ParseCorruptFlag, CorruptCellField, FillCanary, VerifyCanary, HashTrustedBytes, and VerifyTrustedHashes.
// How: uses a SplitMix64 PRNG and HV4-checked BlockTable accessors to mutate cage fields at safepoints without unsafe code.

import oct_base.bits
import oct_base.hash
import oct_heap.cage
import oct_heap.word
import oct_object.elements
import stress

// OCT: tests-only fixed-address canary VirtualAlloc/mmap primitives live in `oct_platform.native`.
// Zero `unsafe` here; all cage writes go through `BlockTable` HV4-checked accessors.

/// Sentinel identifying `oct_checking.corrupt` in checking binaries.
export const CorruptSentinel: str = "OCT_CHECKING_CORRUPT_L3_69"

/// Layer witness connecting `oct_checking.stress`.
export Layer(): int {
    return 1 + stress.Layer()
}

/// Cage test corruption classes K1..K7.
export enum CorruptClass: u8 {
    /// K1: Reference words in slots and elements — random 32-bit indexes (tests rule C1).
    K1
    /// K2: Shape ids in headers — random ids, valid and invalid (tests rule C5).
    K2
    /// K3: Element lengths, capacities, and start offsets (tests rules C4, C8).
    K3
    /// K4: Typed-array byte offsets and backing-store indexes in the cell (tests rules C4, C9, C13).
    K4
    /// K5: External-table indexes and the raw fields that hold them (tests rules C3, C12).
    K5
    /// K6: Typed-array lengths cached in a cell (tests rules C4, C13).
    K6
    /// K7: Function and code-table indexes (tests rule C2).
    K7
}

/// Ordered list of all seven Cage test corruption classes.
export const AllClasses: [7]CorruptClass = [
    CorruptClass.K1,
    CorruptClass.K2,
    CorruptClass.K3,
    CorruptClass.K4,
    CorruptClass.K5,
    CorruptClass.K6,
    CorruptClass.K7,
]

/// Canonical flag name (`"K1"`..`"K7"`) of `c`.
export ClassName(c: CorruptClass): str {
    return match c {
        .K1 { "K1" }
        .K2 { "K2" }
        .K3 { "K3" }
        .K4 { "K4" }
        .K5 { "K5" }
        .K6 { "K6" }
        .K7 { "K7" }
    }
}

/// Cage security rules exercised by `c`.
export RuleTested(c: CorruptClass): str {
    return match c {
        .K1 { "C1" }
        .K2 { "C5" }
        .K3 { "C4, C8" }
        .K4 { "C4, C9, C13" }
        .K5 { "C3, C12" }
        .K6 { "C4, C13" }
        .K7 { "C2" }
    }
}

/// Parses a class token (`"K1"`..`"K7"`, case-insensitive); returns `none` on unknown class (G1).
export ParseCorruptClass(name: str): ?CorruptClass {
    return match name {
        "K1" | "k1" { some(CorruptClass.K1) }
        "K2" | "k2" { some(CorruptClass.K2) }
        "K3" | "k3" { some(CorruptClass.K3) }
        "K4" | "k4" { some(CorruptClass.K4) }
        "K5" | "k5" { some(CorruptClass.K5) }
        "K6" | "k6" { some(CorruptClass.K6) }
        "K7" | "k7" { some(CorruptClass.K7) }
        _ { none }
    }
}

/// Configuration for `--corrupt=<class>,<rate>`.
export struct CorruptConfig {
    /// Selected corruption class K1..K7.
    export class: CorruptClass
    /// Injection period: 0 = disabled, 1 = inject at every safepoint, N = inject with probability 1/N.
    export rate: u32
    /// Deterministic PRNG seed for reproducible runs.
    export seed: u64
}

/// Maximum accepted rate denominator for `--corrupt=<class>,<rate>`.
export const MaxCorruptRate: u32 = 1_000_000

ParseRateU32(s: str): ?u32 {
    bs := s.AsBytes()
    if bs.Len() == 0 || bs.Len() > 7 {
        return none
    }
    var val: u64 = 0
    for b in bs {
        if b < 0x30 || b > 0x39 {
            return none
        }
        val = val *% 10 +% u64(b - 0x30)
        if val > u64(MaxCorruptRate) {
            return none
        }
    }
    return some(Trunc[u32](val))
}

/// Parses `--corrupt=<class>,<rate>` into a `CorruptConfig` with `seed`, returning `none` if malformed (G1).
export ParseCorruptFlag(spec: str, seed: u64): ?CorruptConfig {
    bs := spec.AsBytes()
    var comma: int = -1
    for i in 0..bs.Len() {
        if bs[i] == 0x2C {
            if comma >= 0 {
                return none
            }
            comma = i
        }
    }
    if comma <= 0 || comma + 1 >= bs.Len() {
        return none
    }
    cls := ParseCorruptClass(spec[0..comma]) else {
        return none
    }
    rate := ParseRateU32(spec[comma + 1..bs.Len()]) else {
        return none
    }
    return some(CorruptConfig(class: cls, rate: rate, seed: seed))
}

/// Deterministic SplitMix64 PRNG driving corruption injection and payload generation.
export struct CorruptRng {
    state: u64
}

/// Creates a deterministic PRNG from `seed` (avoiding degenerate 0 via standard SplitMix offset).
export CorruptRng.New(seed: u64): CorruptRng {
    return CorruptRng(state: seed ^ 0x9E37_79B9_7F4A_7C15)
}

/// Advances state and returns the next 64-bit pseudo-random word.
export CorruptRng.NextU64(mut self): u64 {
    self.state = self.state +% 0x9E37_79B9_7F4A_7C15
    var z := self.state
    z = (z ^ (z >> 30)) *% 0xBF58_476D_1CE4_E5B9
    z = (z ^ (z >> 27)) *% 0x94D0_49BB_1331_11EB
    return z ^ (z >> 31)
}

/// Returns the next 32-bit pseudo-random word.
export CorruptRng.NextU32(mut self): u32 {
    return Trunc[u32](self.NextU64() >> 32)
}

/// Returns `true` when the corruptor should inject at the current safepoint for period `rate` (0 = never, 1 = always).
export CorruptRng.ShouldInject(mut self, rate: u32): bool {
    if rate == 0 {
        return false
    }
    if rate == 1 {
        return true
    }
    return (self.NextU32() % rate) == 0
}

/// Generates a class-appropriate 32-bit corrupted payload for classes K1..K7.
export CorruptPayloadU32(rng: mut CorruptRng, class: CorruptClass): u32 {
    r := rng.NextU32()
    pick := r & 7
    return match class {
        .K1 {
            // Mix null (0), null-region (< 2^19), out-of-range high indexes, and random 32-bit indexes (C1).
            if pick == 0 { 0 } else if pick == 1 { 0xFFFF_FFFF } else if pick == 2 { 1 } else { r }
        }
        .K2 {
            // Mix invalid shapes (0, 1, high bit) and arbitrary shape ids (C5).
            if pick == 0 { 0 } else if pick == 1 { 0xFFFF_FFFF } else if pick == 2 { 0x8000_0001 } else { r & 0xFFFF }
        }
        .K3 {
            // Mix 0, huge wrapping capacities/lengths/starts, and random u32 (C4, C8).
            if pick == 0 { 0 } else if pick == 1 { 0xFFFF_FFFF } else if pick == 2 { 0x7FFF_FFFF } else { r }
        }
        .K4 {
            // Mix 0, misaligned offsets, and huge backing-store indexes (C4, C9, C13).
            if pick == 0 { 0 } else if pick == 1 { 0xFFFF_FFFF } else if pick == 2 { 3 } else { r }
        }
        .K5 {
            // Mix 0, stale/out-of-range external-table indexes (C3, C12).
            if pick == 0 { 0 } else if pick == 1 { 0xFFFF_FFFF } else { r }
        }
        .K6 {
            // Mix 0 and inflated cached lengths (C4, C13).
            if pick == 0 { 0 } else if pick == 1 { 0xFFFF_FFFF } else { r }
        }
        .K7 {
            // Mix 0, high/out-of-range function & code-table indexes (C2).
            if pick == 0 { 0 } else if pick == 1 { 0xFFFF_FFFF } else { r }
        }
    }
}

/// Generates a class-appropriate 64-bit corrupted payload for 64-bit cell slots.
export CorruptPayloadU64(rng: mut CorruptRng, class: CorruptClass): u64 {
    lo := u64(CorruptPayloadU32(rng, class))
    hi := u64(rng.NextU32())
    if class == CorruptClass.K1 {
        // Tagged object/string/bigint reference word with corrupted 32-bit index (C1).
        tag_sel := (hi & 3)
        if tag_sel == 0 {
            return bits.TagWord(word.TagObject, Trunc[u32](lo))
        }
        if tag_sel == 1 {
            return bits.TagWord(word.TagString, Trunc[u32](lo))
        }
        return (hi << 32) | lo
    }
    if class == CorruptClass.K4 || class == CorruptClass.K6 {
        // Large byte offset / cached length beyond 32/40-bit cage bounds (C4, C9, C13).
        if (hi & 3) == 0 {
            return 0xFFFF_FFFF_FFFF_FFFF
        }
        if (hi & 3) == 1 {
            return (u64(1) << 40) +% (lo | 7)
        }
        return (hi << 32) | lo
    }
    return (hi << 32) | lo
}

/// Record of one corruption write injected by `oct_checking.corrupt`.
export struct CorruptWrite {
    /// Monotonic write sequence number.
    export seq: u64
    /// Safepoint counter at which the write occurred.
    export safepoint: u64
    /// Corruption class applied.
    export class: CorruptClass
    /// Target cell cage index.
    export cell_idx: u32
    /// Target field byte offset inside the cell.
    export byte_off: u64
    /// Width of the write in bytes (4 or 8).
    export width: u8
    /// Value observed prior to corruption.
    export old_val: u64
    /// Corrupted value written.
    export new_val: u64
}

/// Bounded log of corruption writes recorded during a run.
export view struct CorruptLog {
    entries: List[CorruptWrite]
    total_attempted: u64
    total_applied: u64
}

/// Creates an empty `CorruptLog` backed by `a`.
export CorruptLog.New(a: &Arena): CorruptLog from a {
    return CorruptLog(
        entries: List[CorruptWrite].New(a),
        total_attempted: 0,
        total_applied: 0,
    )
}

/// Records one applied corruption write into the log.
export CorruptLog.Record(
    mut self,
    safepoint: u64,
    class: CorruptClass,
    cell_idx: u32,
    byte_off: u64,
    width: u8,
    old_val: u64,
    new_val: u64,
): OutOfMemory!void {
    self.total_applied += 1
    try self.entries.Push(CorruptWrite(
        seq: self.total_applied,
        safepoint: safepoint,
        class: class,
        cell_idx: cell_idx,
        byte_off: byte_off,
        width: width,
        old_val: old_val,
        new_val: new_val,
    ))
}

/// Returns the recorded writes in application order.
export CorruptLog.Entries(&self): []CorruptWrite from self {
    return self.entries.Items()
}

/// Returns total applied corruption writes (including any beyond arena log capacity if an append failed).
export CorruptLog.AppliedCount(&self): u64 {
    return self.total_applied
}

/// Returns total attempted corruption injections (including skipped, invalid targets).
export CorruptLog.AttemptedCount(&self): u64 {
    return self.total_attempted
}

/// Returns true iff `byte_off` with `width` is a valid target field for `class` inside a cell of `cell_size` bytes.
ValidClassField(class: CorruptClass, cell_size: u64, byte_off: u64, width: u8): bool {
    if width == 4 {
        if (byte_off & 3) != 0 || byte_off +% 4 > cell_size {
            return false
        }
        return match class {
            .K2 { byte_off == cage.OffShapeId }
            .K1 | .K3 | .K4 | .K5 | .K6 | .K7 { byte_off >= cage.CellHeaderBytes }
        }
    }
    if width == 8 {
        if (byte_off & 7) != 0 || byte_off < cage.CellHeaderBytes || byte_off +% 8 > cell_size {
            return false
        }
        return match class {
            .K1 | .K4 | .K6 { true }
            _ { false }
        }
    }
    return false
}

/// Safely injects one corruption write of `class` and `width` (4 or 8 bytes) into live cell `cell_idx` at `byte_off`,
/// validating HV4 cell membership first so invalid/dead targets never assert (G1). Records the write in `log`.
export CorruptCellField(
    h: mut elements.ObjectHeap,
    log: mut CorruptLog,
    rng: mut CorruptRng,
    class: CorruptClass,
    cell_idx: u32,
    cell_size: u64,
    byte_off: u64,
    width: u8,
    safepoint: u64,
): bool {
    log.total_attempted += 1
    if !ValidClassField(class, cell_size, byte_off, width) {
        return false
    }
    bt := h.Blocks()
    c := h.Cage()
    reader := bt.ReadCell(c, cell_idx, cell_size) else {
        return false
    }
    if width == 4 {
        old_val := u64(reader.U32(byte_off))
        new_u32 := CorruptPayloadU32(rng, class)
        ok := if byte_off == cage.OffShapeId {
            bt.CellStoreShapeId(c, cell_idx, cell_size, new_u32)
        } else {
            bt.CellStoreRef32(c, cell_idx, cell_size, byte_off, new_u32)
        }
        if !ok {
            return false
        }
        _ = log.Record(safepoint, class, cell_idx, byte_off, 4, old_val, u64(new_u32)) else {}
        return true
    }
    old_val := reader.Value(byte_off)
    new_u64 := CorruptPayloadU64(rng, class)
    if !bt.CellStoreValue(c, cell_idx, cell_size, byte_off, new_u64) {
        return false
    }
    _ = log.Record(safepoint, class, cell_idx, byte_off, 8, old_val, new_u64) else {}
    return true
}

/// Deterministic byte pattern expected at `byte_off` of a canary guard page seeded with `seed`.
export CanaryByteAt(seed: u64, byte_off: u64): u8 {
    var z := (seed ^ byte_off) +% 0x9E37_79B9_7F4A_7C15
    z = (z ^ (z >> 30)) *% 0xBF58_476D_1CE4_E5B9
    return Trunc[u8]((z >> 24) & 0xFF)
}

/// Fills a canary buffer with the deterministic `CanaryByteAt(seed, i)` pattern.
export FillCanary(buf: mut []u8, seed: u64) {
    for i in 0..buf.Len() {
        buf[i] = CanaryByteAt(seed, Cast[u64](i))
    }
}

/// Verifies a canary buffer against `seed`; returns `none` if intact, or the first mutated byte offset.
export VerifyCanary(buf: []u8, seed: u64): ?u64 {
    for i in 0..buf.Len() {
        off := Cast[u64](i)
        if buf[i] != CanaryByteAt(seed, off) {
            return some(off)
        }
    }
    return none
}

/// Hashes a trusted-table or code-page byte span with SipHash-1-3 (`secret`) for SX32 before/after comparison.
export HashTrustedBytes(secret: hash.Secret, data: []u8): u64 {
    return hash.Sip13Bytes64(data, secret)
}

/// Compares `before` and `after` region hashes against `allowed_mutated`: returns `none` if every changed region
/// was authorized by the engine's own write record, or the index of the first unauthorized mutation (G1).
export VerifyTrustedHashes(before: []u64, after: []u64, allowed_mutated: []bool): ?int {
    if before.Len() != after.Len() || before.Len() != allowed_mutated.Len() {
        return some(0)
    }
    for i in 0..before.Len() {
        if before[i] != after[i] && !allowed_mutated[i] {
            return some(i)
        }
    }
    return none
}
