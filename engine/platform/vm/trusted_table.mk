// Why: Implements a growable trusted-memory table whose power-of-two length masks untrusted indices so out-of-bounds indices never touch uncommitted pages.
// What: `TrustedTable[E]` (`New`, `EntryAddr`, `ExactEntryAddr`, `Get`, `Set`, `Grow`, `GrowZeroed`, `CommittedLen`, `MaxLen`, `QueryPage`, `Release`).
// How: Reserves the maximum power-of-two capacity upfront, commits pages as the length doubles under the owner's lock, initializes slots before release-publishing the new length, and accesses 1/2/4/8-byte entries via relaxed atomic ops.

import oct_base.bits
import native
import std.atomic
import std.math
import std.raw

/// Trusted-space table reserved at its power-of-two maximum and committed by block.
/// Every index read from a cage is masked with the release-published power-of-two committed length via Get,
/// so an out-of-range index always reaches a valid or free-tagged entry and never touches an uncommitted page.
/// The table is shared by `&`: readers take no lock, and growth (`Grow`, `GrowZeroed`) and writes (`Set`) serialize
/// under the owner's lock. An entry of 1, 2, 4 or 8 bytes is read and written whole by one relaxed atomic access, so a `Set` racing
/// a `Get` never tears it.
export linear struct TrustedTable[E: Plain] {
    reservation: Reservation
    base: u64
    max_entries: u32
    committed_entries: atomic.Atomic[u32]
    committed_bytes: atomic.Atomic[u64]
}

/// Reads the entry at `addr`, by one relaxed atomic load when `E` is 1, 2, 4 or 8 bytes. An entry's address is the
/// page-aligned base plus a multiple of its size, so a word-sized entry is aligned to its size. A method only because a
/// free generic function cannot return a `Plain` `E`, which may be a reference (E0602).
TrustedTable[E].EntryValue(&self, addr: u64): E {
    size := SizeOf[E]()
    unsafe "invariant: addr is an entry of a committed, initialized prefix of the table, aligned to SizeOf[E] when that is 1, 2, 4 or 8, and each local word is aligned for E; established by: the callers' mask or bound against the release-published committed length (TrustedTable.New and Grow)" {
        if size == 8 {
            // relaxed; an entry is one value with no ordering of its own
            w := (*raw.FromAddr[atomic.Atomic[u64]](Trunc[uint](addr))).Load(atomic.Relaxed)
            return raw.Read[E](raw.PtrCast[u64, E](raw.Of(&w)))
        }
        if size == 4 {
            // relaxed; as above
            w := (*raw.FromAddr[atomic.Atomic[u32]](Trunc[uint](addr))).Load(atomic.Relaxed)
            return raw.Read[E](raw.PtrCast[u32, E](raw.Of(&w)))
        }
        if size == 2 {
            // relaxed; as above
            w := (*raw.FromAddr[atomic.Atomic[u16]](Trunc[uint](addr))).Load(atomic.Relaxed)
            return raw.Read[E](raw.PtrCast[u16, E](raw.Of(&w)))
        }
        if size == 1 {
            // relaxed; as above
            w := (*raw.FromAddr[atomic.Atomic[u8]](Trunc[uint](addr))).Load(atomic.Relaxed)
            return raw.Read[E](raw.PtrCast[u8, E](raw.Of(&w)))
        }
        return raw.Read[E](raw.FromAddr[E](Trunc[uint](addr)))
    }
}

/// Writes `entry` at `addr`, by one relaxed atomic store when `E` is 1, 2, 4 or 8 bytes (as EntryValue reads it).
/// The local entry is read as a word with ReadUnaligned, since `E` may be less aligned than its size.
StoreEntry[E: Plain](addr: u64, entry: E) {
    size := SizeOf[E]()
    unsafe "invariant: addr is an entry of a committed prefix of the table, aligned to SizeOf[E] when that is 1, 2, 4 or 8, and the local entry's SizeOf[E] bytes are read as one integer of that size at any alignment; established by: the callers' bound against the committed length (TrustedTable.Set, New and Grow)" {
        if size == 8 {
            // relaxed; the owner's lock or the release of the committed length publishes the entry
            (*raw.FromAddr[atomic.Atomic[u64]](Trunc[uint](addr))).Store(raw.ReadUnaligned[u64](raw.PtrCast[E, u64](raw.Of(&entry))), atomic.Relaxed)
            return
        }
        if size == 4 {
            // relaxed; as above
            (*raw.FromAddr[atomic.Atomic[u32]](Trunc[uint](addr))).Store(raw.ReadUnaligned[u32](raw.PtrCast[E, u32](raw.Of(&entry))), atomic.Relaxed)
            return
        }
        if size == 2 {
            // relaxed; as above
            (*raw.FromAddr[atomic.Atomic[u16]](Trunc[uint](addr))).Store(raw.ReadUnaligned[u16](raw.PtrCast[E, u16](raw.Of(&entry))), atomic.Relaxed)
            return
        }
        if size == 1 {
            // relaxed; as above
            (*raw.FromAddr[atomic.Atomic[u8]](Trunc[uint](addr))).Store(raw.Read[u8](raw.PtrCast[E, u8](raw.Of(&entry))), atomic.Relaxed)
            return
        }
        raw.Write[E](raw.FromAddr[E](Trunc[uint](addr)), entry)
    }
}

/// Writes `free_entry` into entries [from, to), all inside the committed prefix and not yet published.
InitEntries[E: Plain](base: u64, from: u32, to: u32, free_entry: E) {
    elem_size := Trunc[u64](SizeOf[E]())
    var i := from
    for i < to {
        StoreEntry[E](base +% (u64(i) *% elem_size), free_entry)
        i = i +% 1
    }
}

/// Reserves a TrustedTable of `max_entries` (power of two) and commits `init_entries` (power of two <= max_entries),
/// initializing every committed slot to `free_entry` before publishing the committed length.
export TrustedTable[E].New(
    max_entries: u32,
    init_entries: u32,
    free_entry: E,
): Error!TrustedTable[E] {
    elem_size := Trunc[u64](SizeOf[E]())
    if elem_size == 0 || !bits.IsPowerOfTwo(u64(max_entries)) || !bits.IsPowerOfTwo(u64(init_entries)) || init_entries > max_entries {
        fail Misaligned
    }
    max_mul := math.MulOverflow[u64](u64(max_entries), elem_size)
    if max_mul.overflow {
        fail RangeError
    }
    reserve_bytes := bits.AlignUpU64(max_mul.value, GranuleAlign) else {
        fail RangeError
    }
    if reserve_bytes > 0x7FFF_FFFF_FFFF_FFFF {
        fail RangeError
    }
    init_mul := math.MulOverflow[u64](u64(init_entries), elem_size)
    if init_mul.overflow {
        fail RangeError
    }
    init_commit_bytes := bits.AlignUpU64(init_mul.value, PageBytes) else {
        fail RangeError
    }
    res := try Reservation.ReserveRegion(reserve_bytes)
    res.Commit(0, init_commit_bytes) else err {
        res.Release()
        fail err
    }
    base := res.Base()
    InitEntries[E](base, 0, init_entries, free_entry)
    t := TrustedTable[E](
        reservation: res,
        base: base,
        max_entries: max_entries,
        committed_entries: atomic.Atomic[u32].New(init_entries),
        committed_bytes: atomic.Atomic[u64].New(init_commit_bytes),
    )
    // release; pairs with the acquire loads of the length in EntryAddr, ExactEntryAddr and CommittedLen
    t.committed_entries.Store(init_entries, atomic.Release)
    return t
}

/// Returns the address of the entry `index` masks to with the release-published power-of-two committed length: a
/// committed, initialized entry whatever `index` is. For entries whose words other tasks access
/// in place, such as shape-table slots; everything else reads by value through Get.
export TrustedTable[E].EntryAddr(&self, index: u32): u64 {
    // acquire; pairs with the release in TrustedTable.New, Grow and GrowZeroed
    len := self.committed_entries.Load(atomic.Acquire)
    return self.base +% (u64(index & (len -% 1)) *% Trunc[u64](SizeOf[E]()))
}

/// Returns the address of entry `index` if it is below the committed length, else none: for callers that must name
/// one entry exactly (for example a shape id given as an argument to mutate).
export TrustedTable[E].ExactEntryAddr(&self, index: u32): ?u64 {
    // acquire; pairs with the release in TrustedTable.New, Grow and GrowZeroed
    len := self.committed_entries.Load(atomic.Acquire)
    if index >= len {
        return none
    }
    // The address is formed from the masked index, which equals `index` here, so a mispredicted bound still reaches
    // only committed entries: `index` may come from an untrusted cage.
    return some(self.base +% (u64(index & (len -% 1)) *% Trunc[u64](SizeOf[E]())))
}

/// Reads the entry at `index`, masking `index` to the release-published power-of-two committed length.
/// Never branches on out-of-range indices and never touches uncommitted pages.
export TrustedTable[E].Get(&self, index: u32): E {
    return self.EntryValue(self.EntryAddr(index))
}

/// Writes `entry` at `index` if `index` is below the current committed length; returns false if out of range.
/// Writers serialize under the owner's lock (e.g., the shape or code table's); readers may race it.
export TrustedTable[E].Set(&self, index: u32, entry: E): bool {
    addr := self.ExactEntryAddr(index) else {
        return false
    }
    StoreEntry[E](addr, entry)
    return true
}

/// Doubles the committed entry count up to `max_entries`, commits newly covered pages, initializes new entries
/// to `free_entry`, and publishes the doubled power-of-two size with a release store. Growers
/// serialize under the owner's lock, so the committed size is read and written by one task at a time; readers only
/// acquire-load the committed length, so they never see an entry before its initialization.
export TrustedTable[E].Grow(&self, free_entry: E): Error!u32 {
    new_len := try self.CommitDoubled()
    InitEntries[E](self.base, new_len >> 1, new_len, free_entry)
    // release; pairs with the acquire loads of the length in EntryAddr, ExactEntryAddr and CommittedLen
    self.committed_entries.Store(new_len, atomic.Release)
    return new_len
}

/// Grow for a table whose free entry is all zero bytes, writing nothing: no write reaches an entry at or past the
/// published length (New and Grow initialize below it, Set and EntryAddr stay below it), and a newly committed page
/// reads zero (`std.vm`), so every new entry already reads free. A doubling then commits pages
/// without touching them, instead of writing every new entry under the owner's lock.
export TrustedTable[E].GrowZeroed(&self): Error!u32 {
    new_len := try self.CommitDoubled()
    // release; as in Grow: pairs with the acquire loads of the length in EntryAddr, ExactEntryAddr and
    // CommittedLen
    self.committed_entries.Store(new_len, atomic.Release)
    return new_len
}

/// Commits the pages twice the committed length needs and returns that length, not yet published. Growers serialize
/// under the owner's lock, so the committed size is read and written by one task at a time.
TrustedTable[E].CommitDoubled(&self): Error!u32 {
    // relaxed; growers serialize under the owner's lock, which orders this load after the last Grow's store
    old_len := self.committed_entries.Load(atomic.Relaxed)
    if old_len >= self.max_entries {
        fail OutOfMemory
    }
    new_len := old_len << 1
    if new_len == 0 || new_len > self.max_entries {
        fail OutOfMemory
    }
    new_mul := math.MulOverflow[u64](u64(new_len), Trunc[u64](SizeOf[E]()))
    if new_mul.overflow {
        fail RangeError
    }
    new_commit_bytes := bits.AlignUpU64(new_mul.value, PageBytes) else {
        fail RangeError
    }
    // relaxed; as above
    cur_bytes := self.committed_bytes.Load(atomic.Relaxed)
    if new_commit_bytes > cur_bytes {
        try self.reservation.Commit(cur_bytes, new_commit_bytes -% cur_bytes)
        // relaxed; as above
        self.committed_bytes.Store(new_commit_bytes, atomic.Relaxed)
    }
    return new_len
}

/// Returns the currently published power-of-two committed entry count.
export TrustedTable[E].CommittedLen(&self): u32 {
    // acquire; pairs with the release in TrustedTable.New, Grow and GrowZeroed
    return self.committed_entries.Load(atomic.Acquire)
}

/// Returns the maximum reserved entry capacity of this table.
export TrustedTable[E].MaxLen(&self): u32 {
    return self.max_entries
}

/// Queries OS page state for the page holding `entry_index`.
/// For tests and checking bins only; never called from shipping binaries.
export TrustedTable[E].QueryPage(&self, entry_index: u32): native.VmQueryInfo {
    if entry_index >= self.max_entries {
        return native.VmQueryInfo(ok: false, is_reserved: false, is_committed: false, prot: native.ProtNone)
    }
    off := u64(entry_index) *% Trunc[u64](SizeOf[E]())
    return self.reservation.QueryPage(off)
}

/// Releases the underlying TrustedTable reservation back to the OS.
export TrustedTable[E].Release(self) {
    TrustedTable(reservation, base, max_entries, committed_entries, committed_bytes) := self
    _ = base
    _ = max_entries
    _ = committed_entries
    _ = committed_bytes
    reservation.Release()
}
