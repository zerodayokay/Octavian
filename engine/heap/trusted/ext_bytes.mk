import std.raw

// Encapsulated single-agent zero-copy host byte backing table for `FlagBufferExternalMem | FlagBufferHostExt`
// `ArrayBuffer`s.
//
// Zero new `unsafe` blocks: reuses `raw_access.mk`'s `RawSliceBytes` and `RawCopyBytes`.
// Single-agent owned inside `runtime.JobQueue`, so reads/writes incur zero lock overhead.
// Addresses are never accepted as raw integers from callers (`SX4`); entries are registered strictly from safe
// slices (`mut []u8`, exclusively owned `HeapList[u8].Items()`, or freeable `AgentTrustedAlloc` copies) whose
// backing memory stays alive until `Unregister`/`UnregisterWith` runs on detach, Halo GC collection, or teardown.
// Recycled entries are reused in O(1) via `free_list` so long-lived server agents keep bounded table size.

struct ExtByteSlot {
    base_addr: u64
    byte_len: u64
    active: bool
    owned_trusted: bool
}

/// Per-agent zero-copy external byte backing table with O(1) free-list slot recycling.
export view struct ExternalBytesTable {
    buf_records: List[ExtByteSlot]
    free_list: List[u32]
    live_count: u32
}

/// Creates an empty `ExternalBytesTable` backed by arena `a`.
export ExternalBytesTable.New(a: &Arena): ExternalBytesTable from a {
    return ExternalBytesTable(
        buf_records: List[ExtByteSlot].New(a),
        free_list: List[u32].New(a),
        live_count: 0,
    )
}

/// Registers writable slice `data` in an O(1) recycled or fresh slot and returns its 1-based `ext_id`.
/// Precondition: the caller keeps `data`'s backing memory pinned and alive (without reallocating/freeing)
/// until `Unregister(ext_id)` completes.
export ExternalBytesTable.RegisterSlice(mut self, data: mut []u8): OutOfMemory!u32 {
    n := Cast[u64](data.Len())
    addr := if n > 0 { u64(raw.Addr(raw.DataMut(data))) } else { u64(0) }
    return try self.RegisterAddr(addr, n, false)
}

/// Registers an exclusively-owned writable backing buffer (`HeapList[u8].Items()`) in an O(1) recycled or fresh
/// slot and returns its 1-based `ext_id` (used by `Inside.AdoptBuffer` so linear-on-failure holds before commit).
/// Precondition: caller transfers exclusive ownership of the mutable buffer backing `data` immediately after
/// registration and calls `Unregister(ext_id)` before freeing it.
export ExternalBytesTable.RegisterOwnedBytes(mut self, data: []u8): OutOfMemory!u32 {
    n := Cast[u64](data.Len())
    addr := if n > 0 { u64(raw.Addr(raw.Data(data))) } else { u64(0) }
    return try self.RegisterAddr(addr, n, false)
}

/// Copies read-only `data` into a freeable off-GC-heap `AgentTrustedAlloc` block and registers it in an O(1)
/// recycled or fresh slot. Freed automatically when `UnregisterWith(ext_id, some(alloc))` runs.
export ExternalBytesTable.RegisterCopy(mut self, alloc: &AgentTrustedAlloc, data: []u8): OutOfMemory!u32 {
    n := Cast[u64](data.Len())
    if n == 0 {
        return try self.RegisterAddr(0, 0, false)
    }
    addr := try alloc.AllocBytes(n, 1)
    RawCopyBytes(addr, data)
    id := self.RegisterAddr(addr, n, true) else {
        _ = alloc.FreeBytes(addr, n, 1)
        fail OutOfMemory
    }
    return id
}

ExternalBytesTable.RegisterAddr(mut self, addr: u64, n: u64, owned_trusted: bool): OutOfMemory!u32 {
    slot := ExtByteSlot(base_addr: addr, byte_len: n, active: true, owned_trusted: owned_trusted)
    if free_idx := self.free_list.Pop() {
        self.buf_records.ItemsMut()[Cast[int](free_idx)] = slot
        self.live_count = self.live_count +% 1
        return free_idx +% 1
    }
    idx := self.buf_records.Len()
    if idx >= 0x7FFF_FFFE {
        fail OutOfMemory
    }
    try self.buf_records.Push(slot)
    self.live_count = self.live_count +% 1
    return Trunc[u32](Cast[u64](idx)) +% 1
}

/// Marks 1-based `ext_id` inactive, clears its backing address, frees any `RegisterCopy` trusted allocation via
/// `alloc`, and pushes its slot onto `free_list` in O(1).
export ExternalBytesTable.UnregisterWith(mut self, ext_id: u32, alloc: ?&AgentTrustedAlloc): bool {
    if ext_id == 0 {
        return false
    }
    idx := Cast[int](ext_id -% 1)
    if idx < 0 || idx >= self.buf_records.Len() || !self.buf_records.Items()[idx].active {
        return false
    }
    prev := self.buf_records.Items()[idx]
    self.buf_records.ItemsMut()[idx] = ExtByteSlot(base_addr: 0, byte_len: 0, active: false, owned_trusted: false)
    if self.live_count > 0 {
        self.live_count = self.live_count -% 1
    }
    _ = self.free_list.Push(ext_id -% 1) else {}
    if prev.owned_trusted && prev.base_addr != 0 && prev.byte_len > 0 {
        if a := alloc {
            _ = a.FreeBytes(prev.base_addr, prev.byte_len, 1)
        }
    }
    return true
}

/// Marks 1-based `ext_id` inactive, clears its backing address, and pushes its slot onto `free_list` in O(1).
/// Must be called BEFORE the caller frees the underlying `HeapList[u8]` or releases a borrowed slice.
export ExternalBytesTable.Unregister(mut self, ext_id: u32): bool {
    return self.UnregisterWith(ext_id, none)
}

/// Bounds-checked copy of `dst.Len()` bytes starting at `off` from live external slot `ext_id` into `dst`.
export ExternalBytesTable.Read(&self, ext_id: u32, off: u64, dst: mut []u8): bool {
    if ext_id == 0 {
        return false
    }
    n := Cast[u64](dst.Len())
    idx := Cast[int](ext_id -% 1)
    items := self.buf_records.Items()
    if idx < 0 || idx >= items.Len() {
        return false
    }
    slot := items[idx]
    if !slot.active || off > slot.byte_len || n > (slot.byte_len -% off) {
        return false
    }
    if n == 0 {
        return true
    }
    if slot.base_addr == 0 {
        return false
    }
    src := RawSliceBytes[ExternalBytesTable](self, slot.base_addr +% off, dst.Len())
    dst.CopyFrom(src)
    return true
}

/// Bounds-checked copy of `src` into live external slot `ext_id` starting at byte offset `off`.
export ExternalBytesTable.Write(&self, ext_id: u32, off: u64, src: []u8): bool {
    if ext_id == 0 {
        return false
    }
    n := Cast[u64](src.Len())
    idx := Cast[int](ext_id -% 1)
    items := self.buf_records.Items()
    if idx < 0 || idx >= items.Len() {
        return false
    }
    slot := items[idx]
    if !slot.active || off > slot.byte_len || n > (slot.byte_len -% off) {
        return false
    }
    if n == 0 {
        return true
    }
    if slot.base_addr == 0 {
        return false
    }
    RawCopyBytes(slot.base_addr +% off, src)
    return true
}

/// Zero-copy borrowed byte view over `[off, off + len)` of live external slot `ext_id`, anchored to `&self`.
/// Precondition: caller holds a shared borrow of the owning agent (`&Inside` / `&runtime.Env`) so no
/// concurrent `Write` or `Unregister` can mutate or free the slot while the returned slice lives.
export ExternalBytesTable.ViewSlice(&self, ext_id: u32, off: u64, len: u64): ?[]u8 from self {
    if ext_id == 0 {
        return none
    }
    idx := Cast[int](ext_id -% 1)
    items := self.buf_records.Items()
    if idx < 0 || idx >= items.Len() {
        return none
    }
    slot := items[idx]
    if !slot.active || off > slot.byte_len || len > (slot.byte_len -% off) || len > 0x7FFF_FFFF_FFFF_FFFF {
        return none
    }
    if len == 0 {
        return some(b"")
    }
    if slot.base_addr == 0 {
        return none
    }
    return some(RawSliceBytes[ExternalBytesTable](self, slot.base_addr +% off, Cast[int](len)))
}

/// Returns the live byte length of `ext_id`, or `0` if invalid/inactive.
export ExternalBytesTable.ByteLen(&self, ext_id: u32): u64 {
    if ext_id == 0 {
        return 0
    }
    idx := Cast[int](ext_id -% 1)
    items := self.buf_records.Items()
    if idx < 0 || idx >= items.Len() {
        return 0
    }
    slot := items[idx]
    return if slot.active { slot.byte_len } else { 0 }
}

/// Returns the total allocated slot count (active + free-list) for verifying O(1) bounded slot compaction.
export ExternalBytesTable.SlotCapacity(&self): u32 {
    return Trunc[u32](Cast[u64](self.buf_records.Len()))
}

/// Returns the number of currently active external byte slots.
export ExternalBytesTable.LiveCount(&self): u32 {
    return self.live_count
}
