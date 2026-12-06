// Why: per-agent trusted metadata such as AgentObjectState needs O(1) word reads and writes without searching allocator slab lists on every access.
// What: TrustedRecord and AgentTrustedAlloc.AllocRecord / FreeRecord.
// How: allocates a zeroed 8-byte-aligned block from AgentTrustedAlloc, ties its lifetime linearly to the borrowing allocator, and bounds-checks Load/Store directly against its byte size.

/// A record of whole words in an agent's trusted allocator, read and written in O(1): a bounds check and one access,
/// where `AgentTrustedAlloc.ReadU64`/`WriteU64` first find the block among the allocator's slabs (objects-core P8: the
/// agent's object-state record, holding PRNG and string/number caches). Linear, and borrowing the allocator,
/// so its block is live for as long as the record is: only `FreeRecord` frees it, and the allocator cannot be released
/// while a record borrows it. The record is the agent's own, so its words are plain loads and stores.
export linear view struct TrustedRecord {
    r_addr: u64
    r_bytes: u64
    marker: [0]&AgentTrustedAlloc
}

/// Allocates a zeroed record of `bytes` bytes (a whole number of words, at least one) from this allocator.
export AgentTrustedAlloc.AllocRecord(&self, bytes: u64): OutOfMemory!TrustedRecord from self {
    if bytes == 0 || (bytes & 7) != 0 {
        fail OutOfMemory
    }
    addr := try self.AllocBytes(bytes, 8)
    r := TrustedRecord(r_addr: addr, r_bytes: bytes, marker: [])
    var off: u64 = 0
    for off < bytes {
        _ = r.Store(off, 0)
        off = off +% 8
    }
    return r
}

/// Frees `r`'s block back to this allocator; false if this allocator does not hold it.
export AgentTrustedAlloc.FreeRecord(&self, r: TrustedRecord): bool {
    TrustedRecord(r_addr, r_bytes, marker) := r
    _ = marker
    return self.FreeBytes(r_addr, r_bytes, 8)
}

/// The record's trusted-space address, for a caller that stores it (an agent's `Cx.object_state`).
export TrustedRecord.Addr(&self): u64 {
    return self.r_addr
}

/// The word at byte `off`; 0 when `off` is misaligned or past the record.
export TrustedRecord.Load(&self, off: u64): u64 {
    if (off & 7) != 0 || off >= self.r_bytes {
        return 0
    }
    return RawRead[u64](self.r_addr +% off)
}

/// Stores `v` at byte `off`; false when `off` is misaligned or past the record.
export TrustedRecord.Store(&self, off: u64, v: u64): bool {
    if (off & 7) != 0 || off >= self.r_bytes {
        return false
    }
    RawWrite[u64](self.r_addr +% off, v)
    return true
}
