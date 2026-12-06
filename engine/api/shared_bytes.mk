// Why: host code accessing SharedArrayBuffers must use tear-free element operations rather than raw Mk slices.
// What: SharedBytes with New, Len, and Load/Store/LoadSeqCst/StoreSeqCst for U8, U16, U32, and U64.
// How: delegates bounds-checked, alignment-checked shared memory reads and writes to oct_heap.shared_mem.

import oct_heap.cage
import oct_heap.shared_mem

/// View of a `SharedArrayBuffer` or typed array / DataView over one.
/// Exposes only tear-free unordered and seq-cst element accessors backed by `oct_heap.shared_mem`, never a Mk slice.
export view struct SharedBytes {
    c: &cage.Cage
    base_off: u64
    byte_len: u64
}

/// Constructs a `SharedBytes` view over `[base_off, base_off + byte_len)` inside shared data cage `c`.
export SharedBytes.New(c: &cage.Cage, base_off: u64, byte_len: u64): SharedBytes from c {
    return SharedBytes(c: c, base_off: base_off, byte_len: byte_len)
}

/// Byte length of the shared region.
export SharedBytes.Len(&self): u64 {
    return self.byte_len
}

/// Unordered 8-bit load at byte `index`, returning `none` if out of bounds.
export SharedBytes.LoadU8(&self, index: u64): ?u8 {
    if index >= self.byte_len {
        return none
    }
    return some(shared_mem.Load8(self.c, self.base_off +% index))
}

/// Unordered 8-bit store at byte `index`, returning `false` if out of bounds.
export SharedBytes.StoreU8(&self, index: u64, v: u8): bool {
    if index >= self.byte_len {
        return false
    }
    shared_mem.Store8(self.c, self.base_off +% index, v)
    return true
}

/// Sequentially-consistent 8-bit load at byte `index`, returning `none` if out of bounds.
export SharedBytes.LoadSeqCstU8(&self, index: u64): ?u8 {
    if index >= self.byte_len {
        return none
    }
    return some(shared_mem.LoadSeqCst8(self.c, self.base_off +% index))
}

/// Sequentially-consistent 8-bit store at byte `index`, returning `false` if out of bounds.
export SharedBytes.StoreSeqCstU8(&self, index: u64, v: u8): bool {
    if index >= self.byte_len {
        return false
    }
    shared_mem.StoreSeqCst8(self.c, self.base_off +% index, v)
    return true
}

/// Unordered 16-bit load at 2-byte aligned byte `offset`, returning `none` if out of bounds or unaligned.
export SharedBytes.LoadU16(&self, offset: u64): ?u16 {
    if offset > self.byte_len || self.byte_len -% offset < 2 || ((self.base_off +% offset) & 1) != 0 {
        return none
    }
    return some(shared_mem.Load16(self.c, self.base_off +% offset))
}

/// Unordered 16-bit store at 2-byte aligned byte `offset`, returning `false` if out of bounds or unaligned.
export SharedBytes.StoreU16(&self, offset: u64, v: u16): bool {
    if offset > self.byte_len || self.byte_len -% offset < 2 || ((self.base_off +% offset) & 1) != 0 {
        return false
    }
    shared_mem.Store16(self.c, self.base_off +% offset, v)
    return true
}

/// Sequentially-consistent 16-bit load at 2-byte aligned byte `offset`, returning `none` if out of bounds or unaligned.
export SharedBytes.LoadSeqCstU16(&self, offset: u64): ?u16 {
    if offset > self.byte_len || self.byte_len -% offset < 2 || ((self.base_off +% offset) & 1) != 0 {
        return none
    }
    return some(shared_mem.LoadSeqCst16(self.c, self.base_off +% offset))
}

/// Sequentially-consistent 16-bit store at 2-byte aligned byte `offset`, returning `false` if out of bounds or unaligned.
export SharedBytes.StoreSeqCstU16(&self, offset: u64, v: u16): bool {
    if offset > self.byte_len || self.byte_len -% offset < 2 || ((self.base_off +% offset) & 1) != 0 {
        return false
    }
    shared_mem.StoreSeqCst16(self.c, self.base_off +% offset, v)
    return true
}

/// Unordered 32-bit load at 4-byte aligned byte `offset`, returning `none` if out of bounds or unaligned.
export SharedBytes.LoadU32(&self, offset: u64): ?u32 {
    if offset > self.byte_len || self.byte_len -% offset < 4 || ((self.base_off +% offset) & 3) != 0 {
        return none
    }
    return some(shared_mem.Load32(self.c, self.base_off +% offset))
}

/// Unordered 32-bit store at 4-byte aligned byte `offset`, returning `false` if out of bounds or unaligned.
export SharedBytes.StoreU32(&self, offset: u64, v: u32): bool {
    if offset > self.byte_len || self.byte_len -% offset < 4 || ((self.base_off +% offset) & 3) != 0 {
        return false
    }
    shared_mem.Store32(self.c, self.base_off +% offset, v)
    return true
}

/// Sequentially-consistent 32-bit load at 4-byte aligned byte `offset`, returning `none` if out of bounds or unaligned.
export SharedBytes.LoadSeqCstU32(&self, offset: u64): ?u32 {
    if offset > self.byte_len || self.byte_len -% offset < 4 || ((self.base_off +% offset) & 3) != 0 {
        return none
    }
    return some(shared_mem.LoadSeqCst32(self.c, self.base_off +% offset))
}

/// Sequentially-consistent 32-bit store at 4-byte aligned byte `offset`, returning `false` if out of bounds or unaligned.
export SharedBytes.StoreSeqCstU32(&self, offset: u64, v: u32): bool {
    if offset > self.byte_len || self.byte_len -% offset < 4 || ((self.base_off +% offset) & 3) != 0 {
        return false
    }
    shared_mem.StoreSeqCst32(self.c, self.base_off +% offset, v)
    return true
}

/// Unordered 64-bit load at 8-byte aligned byte `offset`, returning `none` if out of bounds or unaligned.
export SharedBytes.LoadU64(&self, offset: u64): ?u64 {
    if offset > self.byte_len || self.byte_len -% offset < 8 || ((self.base_off +% offset) & 7) != 0 {
        return none
    }
    return some(shared_mem.Load64(self.c, self.base_off +% offset))
}

/// Unordered 64-bit store at 8-byte aligned byte `offset`, returning `false` if out of bounds or unaligned.
export SharedBytes.StoreU64(&self, offset: u64, v: u64): bool {
    if offset > self.byte_len || self.byte_len -% offset < 8 || ((self.base_off +% offset) & 7) != 0 {
        return false
    }
    shared_mem.Store64(self.c, self.base_off +% offset, v)
    return true
}

/// Sequentially-consistent 64-bit load at 8-byte aligned byte `offset`, returning `none` if out of bounds or unaligned.
export SharedBytes.LoadSeqCstU64(&self, offset: u64): ?u64 {
    if offset > self.byte_len || self.byte_len -% offset < 8 || ((self.base_off +% offset) & 7) != 0 {
        return none
    }
    return some(shared_mem.LoadSeqCst64(self.c, self.base_off +% offset))
}

/// Sequentially-consistent 64-bit store at 8-byte aligned byte `offset`, returning `false` if out of bounds or unaligned.
export SharedBytes.StoreSeqCstU64(&self, offset: u64, v: u64): bool {
    if offset > self.byte_len || self.byte_len -% offset < 8 || ((self.base_off +% offset) & 7) != 0 {
        return false
    }
    shared_mem.StoreSeqCst64(self.c, self.base_off +% offset, v)
    return true
}
