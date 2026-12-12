import oct_heap.trusted
import std.dyn

// Zero-copy host-backed external `ArrayBuffer` dispatch on `runtime.Env`.
//
// Dispatched when `InstanceArrayBuffer.OffBufferExt` carries `FlagBufferExternalMem | FlagBufferHostExt`.
// - Standard slice / `HeapList[u8]` external buffers (`ext_id` with bit 31 clear) route directly to
//   `env.jobs.ext_bytes: trusted.ExternalBytesTable` (zero copies, works in normal and lockdown modes,
//   supports zero-copy `ViewSlice` for `Inside.BytesView` and `gen octavian.Bind` `[]u8` parameters).
// - Host-callback external buffers (`ext_id` with `HostExtCbIdBit` set) route to `env.jobs.host_ext_cbs`
//   (`HostExtReadFn` / `HostExtWriteFn` invoked with `EnterHooks.buffer_host` + `ctx`).

/// Bit 31 in `OffBufferExt`'s low 32-bit id distinguishing callback-backed host buffers from `ExternalBytesTable` slots.
export const HostExtCbIdBit: u32 = u32(1) << 31

/// Callback signature for reading bytes from a host-managed external `ArrayBuffer` (`(host, ctx, offset, dst) -> ok`).
export type HostExtReadFn = fn(?dyn.SharedRef, u64, u64, mut []u8): bool

/// Callback signature for writing bytes into a host-managed external `ArrayBuffer` (`(host, ctx, offset, src) -> ok`).
export type HostExtWriteFn = fn(?dyn.SharedRef, u64, u64, []u8): bool

/// One callback-backed host external buffer registration with O(1) free-list recycling.
struct HostExtCbSlot {
    ctx: u64
    byte_len: u64
    read_fn: ?HostExtReadFn
    write_fn: ?HostExtWriteFn
    active: bool
}

/// Per-agent table of callback-backed host external buffers (`0` unsafe, O(1) slot recycling).
export view struct HostExtCbTable {
    slots: List[HostExtCbSlot]
    free_list: List[u32]
}

/// Creates an empty `HostExtCbTable` backed by arena `a`.
export HostExtCbTable.New(a: &Arena): HostExtCbTable from a {
    return HostExtCbTable(
        slots: List[HostExtCbSlot].New(a),
        free_list: List[u32].New(a),
    )
}

/// Attaches the default `EnterHooks.buffer_host` passed to callback-backed host external buffers.
export JobQueue.SetDefaultBufferHost(mut self, host: ?dyn.SharedRef into self) {
    self.default_buffer_host = host
}

/// Borrows the agent's `trusted.ExternalBytesTable` for zero-copy host `ExternalMem` buffers.
export JobQueue.ExtBytes(&self): &trusted.ExternalBytesTable from self {
    return &self.ext_bytes
}

/// Mutably borrows the agent's `trusted.ExternalBytesTable` for registering/unregistering slots.
export JobQueue.ExtBytesMut(mut self): mut trusted.ExternalBytesTable from self {
    return mut self.ext_bytes
}

/// Registers a callback-backed host external buffer and returns its `HostExtCbIdBit`-tagged id.
export JobQueue.RegisterHostExtCb(
    mut self,
    ctx: u64,
    byte_len: u64,
    read_fn: ?HostExtReadFn,
    write_fn: ?HostExtWriteFn,
): OutOfMemory!u32 {
    entry := HostExtCbSlot(
        ctx: ctx,
        byte_len: byte_len,
        read_fn: read_fn,
        write_fn: write_fn,
        active: true,
    )
    if free_idx := self.host_ext_cbs.free_list.Pop() {
        self.host_ext_cbs.slots.ItemsMut()[Cast[int](free_idx)] = entry
        return (free_idx +% 1) | HostExtCbIdBit
    }
    idx := self.host_ext_cbs.slots.Len()
    if idx >= 0x7FFF_FFFE {
        fail OutOfMemory
    }
    try self.host_ext_cbs.slots.Push(entry)
    return (Trunc[u32](Cast[u64](idx)) +% 1) | HostExtCbIdBit
}

/// Unregisters a `HostExtCbIdBit`-tagged callback buffer and recycles its slot in O(1).
export JobQueue.UnregisterHostExtCb(mut self, ext_id: u32): bool {
    if (ext_id & HostExtCbIdBit) == 0 {
        return false
    }
    raw_id := ext_id & ~HostExtCbIdBit
    if raw_id == 0 {
        return false
    }
    idx := Cast[int](raw_id -% 1)
    if idx < 0 || idx >= self.host_ext_cbs.slots.Len() || !self.host_ext_cbs.slots.Items()[idx].active {
        return false
    }
    self.host_ext_cbs.slots.ItemsMut()[idx] = HostExtCbSlot(
        ctx: 0,
        byte_len: 0,
        read_fn: none,
        write_fn: none,
        active: false,
    )
    _ = self.host_ext_cbs.free_list.Push(raw_id -% 1) else {}
    return true
}

/// Returns total allocated callback-slot count (active + recycled) for compaction verification.
export JobQueue.HostExtCbCapacity(&self): u32 {
    return Trunc[u32](Cast[u64](self.host_ext_cbs.slots.Len()))
}

/// Reads `dst.Len()` bytes starting at `off` from host external buffer `ext_id`.
export Env.HostExtRead(&self, ext_id: u32, off: u64, dst: mut []u8): bool {
    if (ext_id & HostExtCbIdBit) != 0 {
        raw_id := ext_id & ~HostExtCbIdBit
        if raw_id == 0 {
            return false
        }
        idx := Cast[int](raw_id -% 1)
        items := self.jobs.host_ext_cbs.slots.Items()
        if idx < 0 || idx >= items.Len() {
            return false
        }
        slot := items[idx]
        n := Cast[u64](dst.Len())
        if !slot.active || off > slot.byte_len || n > (slot.byte_len -% off) {
            return false
        }
        if n == 0 {
            return true
        }
        rf := slot.read_fn else {
            return false
        }
        return rf(self.jobs.default_buffer_host, slot.ctx, off, dst)
    }
    return self.jobs.ext_bytes.Read(ext_id, off, dst)
}

/// Writes `src` bytes starting at `off` into host external buffer `ext_id`.
export Env.HostExtWrite(&self, ext_id: u32, off: u64, src: []u8): bool {
    if (ext_id & HostExtCbIdBit) != 0 {
        raw_id := ext_id & ~HostExtCbIdBit
        if raw_id == 0 {
            return false
        }
        idx := Cast[int](raw_id -% 1)
        items := self.jobs.host_ext_cbs.slots.Items()
        if idx < 0 || idx >= items.Len() {
            return false
        }
        slot := items[idx]
        n := Cast[u64](src.Len())
        if !slot.active || off > slot.byte_len || n > (slot.byte_len -% off) {
            return false
        }
        if n == 0 {
            return true
        }
        wf := slot.write_fn else {
            return false
        }
        return wf(self.jobs.default_buffer_host, slot.ctx, off, src)
    }
    return self.jobs.ext_bytes.Write(ext_id, off, src)
}

/// Returns a zero-copy borrowed byte slice over `[off, off + len)` of a slice/`HeapList`-backed host external buffer,
/// or `none` for callback-backed or invalid/out-of-bounds buffers. Borrows only `JobQueue` (disjoint from `env.s`).
export JobQueue.HostExtViewSlice(&self, ext_id: u32, off: u64, len: u64): ?[]u8 from self {
    if (ext_id & HostExtCbIdBit) != 0 {
        return none
    }
    return self.ext_bytes.ViewSlice(ext_id, off, len)
}

/// Returns a zero-copy borrowed byte slice over `[off, off + len)` of a slice/`HeapList`-backed host external buffer,
/// or `none` for callback-backed or invalid/out-of-bounds buffers.
export Env.HostExtViewSlice(&self, ext_id: u32, off: u64, len: u64): ?[]u8 from self {
    return self.jobs.HostExtViewSlice(ext_id, off, len)
}

/// Returns the live byte length of host external buffer `ext_id`, or `0` if invalid/inactive.
export Env.HostExtByteLen(&self, ext_id: u32): u64 {
    if (ext_id & HostExtCbIdBit) != 0 {
        raw_id := ext_id & ~HostExtCbIdBit
        if raw_id == 0 {
            return 0
        }
        idx := Cast[int](raw_id -% 1)
        items := self.jobs.host_ext_cbs.slots.Items()
        if idx < 0 || idx >= items.Len() {
            return 0
        }
        slot := items[idx]
        return if slot.active { slot.byte_len } else { 0 }
    }
    return self.jobs.ext_bytes.ByteLen(ext_id)
}
