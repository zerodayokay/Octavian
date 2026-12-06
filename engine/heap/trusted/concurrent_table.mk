// Why: shared symbol, string-interning, and runtime hash tables need a lock-free-read concurrent hash map in trusted space with safe table growth.
// What: ConcurrentTable[K, V], SlotTag* constants, ConcurrentStripeCount, and generation/cap defaults.
// How: uses 32 writer stripes for mutations, a per-slot atomic sequence word (even/odd tag + version) for tear-free optimistic reader retries, and retires replaced table PageRuns onto TrustedSpace until cluster teardown.

import oct_base.bits
import oct_platform.vm
import std.atomic

/// Slot state tag: unoccupied empty slot (terminates open-addressing probe chains).
export const SlotTagEmpty: u8 = 0

/// Slot state tag: writer in progress (lock-free readers spin-pause until stable).
export const SlotTagWriting: u8 = 1

/// Slot state tag: live occupied entry holding a valid (key, value) pair.
export const SlotTagOccupied: u8 = 2

/// Slot state tag: removed entry tombstone/free tag (fails every lookup, preserves probe chains).
export const SlotTagTombstone: u8 = 3

/// Number of writer stripes protecting ConcurrentTable mutations (lock rank 5).
export const ConcurrentStripeCount: int = 32

/// Default maximum table generations tracked in ConcurrentTable's TrustedTable descriptor table.
export const DefaultConcurrentTableMaxGens: u32 = 4096

/// Default initial committed generation descriptor entries in TrustedTable.
export const DefaultConcurrentTableInitGens: u32 = 16

const MaxPlainElemBytes: int = 512
const MaxPlainElemAlign: int = 16

struct ConcurrentTableDesc {
    run: PageRun
    cap: u32
    reserved: u32
}

const EmptyConcurrentTableDesc: ConcurrentTableDesc = ConcurrentTableDesc(
    run: PageRun(p_start: 0, p_count: 0, p_offset: 0, p_addr: 0),
    cap: 0,
    reserved: 0,
)

WritePlainToSlot[T: Plain](base_addr: u64, byte_off: u64, val: T, word_count: int) {
    RawWritePlainWords[T, 66](base_addr, byte_off, val, word_count)
}

ReadPlainFromSlot[T: Plain](base_addr: u64, byte_off: u64, word_count: int): T {
    return RawReadPlainWords[T, 66](base_addr, byte_off, word_count)
}

ZeroSlotPayload(base_addr: u64, byte_off: u64, word_count: int) {
    RawZeroAtomicU64Words(base_addr +% byte_off, word_count)
}

LoadSlotSeqAcquire(slot_addr: u64): u64 {
    // acquire; pairs with Release store on slot seq word in Insert/Remove
    return RawAtomicU64(slot_addr).Load(atomic.Acquire)
}

LoadSlotSeqRelaxed(slot_addr: u64): u64 {
    // relaxed; ordered by preceding Acquire fence
    return RawAtomicU64(slot_addr).Load(atomic.Relaxed)
}

StoreSlotSeqRelease(slot_addr: u64, val: u64) {
    // release; pairs with Acquire load on slot seq word in Get/Probe
    RawAtomicU64(slot_addr).Store(val, atomic.Release)
}

StoreSlotSeqRelaxed(slot_addr: u64, val: u64) {
    // relaxed; ordered by subsequent Release fence before payload writes
    RawAtomicU64(slot_addr).Store(val, atomic.Relaxed)
}

CasSlotSeq(slot_addr: u64, expected: u64, desired: u64): (ok: bool, value: u64) {
    // acq_rel/acquire; pairs with Release stores and AcqRel CAS on slot seq word
    return RawAtomicU64(slot_addr).CompareExchange(expected, desired, atomic.AcqRel, atomic.Acquire)
}

LoadSlotHashRelaxed(slot_addr: u64): u64 {
    // relaxed; ordered by Acquire fence before seq re-check
    return RawAtomicU64(slot_addr +% 8).Load(atomic.Relaxed)
}

StoreSlotHashRelaxed(slot_addr: u64, h: u64) {
    // relaxed; published by subsequent Release store on slot seq word
    RawAtomicU64(slot_addr +% 8).Store(h, atomic.Relaxed)
}

InitTableRunSlots(run: PageRun, cap: u32, slot_bytes: u64) {
    base := run.Addr()
    var i: u32 = 0
    for i < cap {
        slot_addr := base +% (u64(i) *% slot_bytes)
        StoreSlotSeqRelaxed(slot_addr, 0)
        i = i +% 1
    }
}

PagesForTableCap(cap: u32, slot_bytes: u64): vm.Error!u32 {
    bytes := u64(cap) *% slot_bytes
    if bytes == 0 || (u64(cap) != 0 && (bytes / u64(cap)) != slot_bytes) {
        fail vm.RangeError
    }
    pages_u64 := (bytes +% (PageSize -% 1)) / PageSize
    if pages_u64 == 0 || pages_u64 > 0xFFFF_FFFF {
        fail vm.RangeError
    }
    return Trunc[u32](pages_u64)
}

struct WriterStripe {
    // lock `ConcurrentTable`'s writer stripe
    spin: atomic.Spin[u32]
}

/// Lock-free open-addressed concurrent hash table over TrustedTable and TrustedSpace.
/// Readers are completely lock-free via Acquire loads of the active table generation and masked TrustedTable.Get lookup;
/// writers serialize on striped `atomic.Spin` locks and retire replaced PageRuns onto TrustedSpace until Teardown.
export linear struct ConcurrentTable[K: Plain, V: Plain] {
    descs: vm.TrustedTable[ConcurrentTableDesc]
    stripes_run: PageRun
    active_gen: atomic.Atomic[u32]
    live_count: atomic.Atomic[u32]
    tombstone_count: atomic.Atomic[u32]
    hash_fn: fn(K): u64
    eq_fn: fn(K, K): bool
    k_words: int
    v_words: int
    slot_bytes: u64
}

/// Reserves and initializes a ConcurrentTable with power-of-two `init_cap` and `max_gens` table generations (VH B4, SX8).
export ConcurrentTable[K, V].NewWithMaxGens(
    pool: &TrustedPool,
    init_cap: u32,
    max_gens: u32,
    hash_fn: fn(K): u64,
    eq_fn: fn(K, K): bool,
): vm.Error!ConcurrentTable[K, V] {
    if init_cap < 4 || !bits.IsPowerOfTwo(u64(init_cap)) {
        fail vm.Misaligned
    }
    if max_gens < 2 || !bits.IsPowerOfTwo(u64(max_gens)) {
        fail vm.Misaligned
    }
    k_bytes := SizeOf[K]()
    v_bytes := SizeOf[V]()
    if k_bytes > MaxPlainElemBytes || v_bytes > MaxPlainElemBytes || AlignOf[K]() > MaxPlainElemAlign || AlignOf[V]() > MaxPlainElemAlign {
        fail vm.RangeError
    }
    k_words := (k_bytes + 7) / 8
    v_words := (v_bytes + 7) / 8
    slot_bytes := Trunc[u64](2 + k_words + v_words) *% 8
    pages := try PagesForTableCap(init_cap, slot_bytes)
    stripe_bytes := Trunc[u64](ConcurrentStripeCount) *% Trunc[u64](SizeOf[WriterStripe]())
    stripe_pages := Trunc[u32]((stripe_bytes +% (PageSize -% 1)) / PageSize)

    init_gens := if max_gens < DefaultConcurrentTableInitGens { max_gens } else { DefaultConcurrentTableInitGens }
    var tbl := try vm.TrustedTable[ConcurrentTableDesc].New(max_gens, init_gens, EmptyConcurrentTableDesc)
    s_run := pool.AllocPages(stripe_pages) else err {
        tbl.Release()
        fail err
    }
    run0 := pool.AllocPages(pages) else err {
        pool.FreePages(s_run) else {}
        tbl.Release()
        fail err
    }
    s_stride := Trunc[u64](SizeOf[WriterStripe]())
    for si in 0..ConcurrentStripeCount {
        saddr := s_run.Addr() +% (Trunc[u64](si) *% s_stride)
        RawWrite[WriterStripe](saddr, WriterStripe(spin: atomic.Spin[u32].New(0)))
    }
    InitTableRunSlots(run0, init_cap, slot_bytes)
    _ = tbl.Set(0, ConcurrentTableDesc(run: run0, cap: init_cap, reserved: 0))

    return ConcurrentTable[K, V](
        descs: tbl,
        stripes_run: s_run,
        active_gen: atomic.Atomic[u32].New(0),
        live_count: atomic.Atomic[u32].New(0),
        tombstone_count: atomic.Atomic[u32].New(0),
        hash_fn: hash_fn,
        eq_fn: eq_fn,
        k_words: k_words,
        v_words: v_words,
        slot_bytes: slot_bytes,
    )
}

/// Reserves and initializes a ConcurrentTable with power-of-two `init_cap` and default generation table capacity (VH B4, SX8).
export ConcurrentTable[K, V].New(
    pool: &TrustedPool,
    init_cap: u32,
    hash_fn: fn(K): u64,
    eq_fn: fn(K, K): bool,
): vm.Error!ConcurrentTable[K, V] {
    return try ConcurrentTable[K, V].NewWithMaxGens(pool, init_cap, DefaultConcurrentTableMaxGens, hash_fn, eq_fn)
}

/// Returns the approximate number of live entries in the table.
export ConcurrentTable[K, V].Len(&self): u32 {
    // acquire; pairs with AcqRel FetchAdd/FetchSub in Insert/Remove
    return self.live_count.Load(atomic.Acquire)
}

/// Returns the number of tombstoned slots currently in the active table.
export ConcurrentTable[K, V].Tombstones(&self): u32 {
    // acquire; pairs with AcqRel/Release in Remove/Resize
    return self.tombstone_count.Load(atomic.Acquire)
}

/// Returns the current active table capacity (power of two).
export ConcurrentTable[K, V].Cap(&self): u32 {
    // acquire; pairs with AcqRel CAS in ResizeLocked
    cur_gen := self.active_gen.Load(atomic.Acquire)
    return self.descs.Get(cur_gen).cap
}

/// Returns the current active table generation (number of growths/compactions performed).
export ConcurrentTable[K, V].Generation(&self): u32 {
    // acquire; pairs with AcqRel CAS in ResizeLocked
    return self.active_gen.Load(atomic.Acquire)
}

/// Returns the SlotTag constant (`0..3`) for `slot_index` (masked to active table capacity) via TrustedTable.Get (SX8).
export ConcurrentTable[K, V].SlotTagAt(&self, slot_index: u32): u8 {
    // acquire; pairs with AcqRel CAS in ResizeLocked
    cur_gen := self.active_gen.Load(atomic.Acquire)
    desc := self.descs.Get(cur_gen)
    if desc.cap == 0 {
        return SlotTagEmpty
    }
    masked := slot_index & (desc.cap -% 1)
    slot_addr := desc.run.Addr() +% (u64(masked) *% self.slot_bytes)
    seq := LoadSlotSeqAcquire(slot_addr)
    return Trunc[u8](seq & 3)
}

/// Lock-free lookup of `key` using caller-provided `key_hash`, masking slot index to the active table capacity (VH B4, SX8).
/// Removed (tombstoned) entries always fail lookup; returns none if absent.
export ConcurrentTable[K, V].GetWithHash(&self, key: K, key_hash: u64): ?V {
    // acquire; pairs with AcqRel CAS in ResizeLocked
    cur_gen := self.active_gen.Load(atomic.Acquire)
    desc := self.descs.Get(cur_gen)
    cap := desc.cap
    if cap == 0 || !bits.IsPowerOfTwo(u64(cap)) {
        return none
    }
    base := desc.run.Addr()
    mask := u64(cap -% 1)
    start := key_hash & mask
    v_off := 16 +% (Trunc[u64](self.k_words) *% 8)
    eq := self.eq_fn
    var step: u32 = 0
    for step < cap {
        slot_idx := (start +% u64(step)) & mask
        slot_addr := base +% (slot_idx *% self.slot_bytes)
        for {
            s1 := LoadSlotSeqAcquire(slot_addr)
            tag := Trunc[u8](s1 & 3)
            if tag == SlotTagEmpty {
                return none
            }
            if tag == SlotTagTombstone {
                break
            }
            if tag == SlotTagWriting {
                atomic.Pause()
                continue
            }
            h := LoadSlotHashRelaxed(slot_addr)
            if h != key_hash {
                // acquire; pairs with Release fence before payload writes in writer
                atomic.Fence(atomic.Acquire)
                s2 := LoadSlotSeqRelaxed(slot_addr)
                if s1 != s2 {
                    continue
                }
                break
            }
            k_read := ReadPlainFromSlot[K](slot_addr, 16, self.k_words)
            v_read := ReadPlainFromSlot[V](slot_addr, v_off, self.v_words)
            // acquire; pairs with Release fence before payload writes in writer
            atomic.Fence(atomic.Acquire)
            s2 := LoadSlotSeqRelaxed(slot_addr)
            if s1 != s2 {
                continue
            }
            if eq(k_read, key) {
                return some(v_read)
            }
            break
        }
        step = step +% 1
    }
    return none
}

/// Lock-free lookup of `key` using the table's hash function (VH B4, SX8).
export ConcurrentTable[K, V].Get(&self, key: K): ?V {
    hf := self.hash_fn
    return self.GetWithHash(key, hf(key))
}

ConcurrentTable[K, V].StripeRef(&self, idx: int): &WriterStripe from self {
    saddr := self.stripes_run.Addr() +% (Trunc[u64](idx) *% Trunc[u64](SizeOf[WriterStripe]()))
    return RawRef[ConcurrentTable[K, V], WriterStripe](self, saddr)
}

ConcurrentTable[K, V].LockStripe(&self, key_hash: u64): int {
    sidx := Trunc[int](key_hash & u64(ConcurrentStripeCount -% 1))
    return sidx
}

ConcurrentTable[K, V].ResizeAllLocked(&self, pool: &TrustedPool, min_live_needed: u32): vm.Error!void {
    // Acquire all stripes in ascending order (0..ConcurrentStripeCount-1) to serialize growth cleanly (lock rank 5).
    // relaxed; exclusive access once all stripes 0..ConcurrentStripeCount-1 are locked
    cur_gen := self.active_gen.Load(atomic.Relaxed)
    desc := self.descs.Get(cur_gen)
    old_cap := desc.cap
    // relaxed; all writer stripes are held exclusively
    live := self.live_count.Load(atomic.Relaxed)
    // relaxed; all writer stripes are held exclusively
    tombs := self.tombstone_count.Load(atomic.Relaxed)
    used_u64 := u64(live) +% u64(tombs)
    if (used_u64 +% u64(min_live_needed)) *% 2 < u64(old_cap) {
        return
    }

    var new_cap := old_cap
    if (u64(live) +% u64(min_live_needed)) *% 4 >= u64(old_cap) {
        new_cap = old_cap << 1
        if new_cap == 0 {
            fail OutOfMemory
        }
    }

    new_pages := try PagesForTableCap(new_cap, self.slot_bytes)
    new_run := try pool.AllocPages(new_pages)
    InitTableRunSlots(new_run, new_cap, self.slot_bytes)

    old_base := desc.run.Addr()
    new_base := new_run.Addr()
    new_mask := u64(new_cap -% 1)
    v_off := 16 +% (Trunc[u64](self.k_words) *% 8)
    var copied: u32 = 0

    var s: u32 = 0
    for s < old_cap {
        old_slot := old_base +% (u64(s) *% self.slot_bytes)
        seq := LoadSlotSeqRelaxed(old_slot)
        if Trunc[u8](seq & 3) == SlotTagOccupied {
            h := LoadSlotHashRelaxed(old_slot)
            k_val := ReadPlainFromSlot[K](old_slot, 16, self.k_words)
            v_val := ReadPlainFromSlot[V](old_slot, v_off, self.v_words)

            start := h & new_mask
            var step: u32 = 0
            var placed := false
            for step < new_cap {
                dst_idx := (start +% u64(step)) & new_mask
                dst_slot := new_base +% (dst_idx *% self.slot_bytes)
                if LoadSlotSeqRelaxed(dst_slot) == 0 {
                    StoreSlotHashRelaxed(dst_slot, h)
                    WritePlainToSlot[K](dst_slot, 16, k_val, self.k_words)
                    WritePlainToSlot[V](dst_slot, v_off, v_val, self.v_words)
                    StoreSlotSeqRelaxed(dst_slot, (u64(1) << 2) | u64(SlotTagOccupied))
                    placed = true
                    copied = copied +% 1
                    break
                }
                step = step +% 1
            }
            if !placed {
                pool.FreePages(new_run) else {}
                fail OutOfMemory
            }
        }
        s = s +% 1
    }
    _ = copied

    new_gen := cur_gen +% 1
    if new_gen >= self.descs.MaxLen() {
        pool.FreePages(new_run) else {}
        fail OutOfMemory
    }
    // Every stripe is held, so this task is the descriptor table's only grower and writer (TrustedTable.Grow, Q3).
    if new_gen >= self.descs.CommittedLen() {
        _ = self.descs.Grow(EmptyConcurrentTableDesc) else err {
            pool.FreePages(new_run) else {}
            fail err
        }
    }

    // Retire the replaced table onto TrustedSpace BEFORE publishing new_gen.
    pool.RetireRun(desc.run) else err {
        pool.FreePages(new_run) else {}
        fail err
    }

    // Readers reach generation new_gen only after the active_gen CAS below publishes it.
    _ = self.descs.Set(new_gen, ConcurrentTableDesc(run: new_run, cap: new_cap, reserved: 0))

    // release; pairs with the acquire loads of tombstone_count in InsertCore and Tombstones; all stripes
    // are held, so this resets the count for the new table
    self.tombstone_count.Store(0, atomic.Release)
    // acq_rel/acquire; pairs with the acquire loads of active_gen in GetWithHash, InsertCore, RemoveCore
    // and Cap: publishes the new active generation to lock-free readers
    res := self.active_gen.CompareExchange(cur_gen, new_gen, atomic.AcqRel, atomic.Acquire)
    if !res.ok {
        pool.FreePages(new_run) else {}
        fail OutOfMemory
    }
}

ConcurrentTable[K, V].GrowWithAllStripes(&self, idx: int, pool: &TrustedPool, min_live_needed: u32): vm.Error!void {
    if idx >= ConcurrentStripeCount {
        try self.ResizeAllLocked(pool, min_live_needed)
        return
    }
    var g := self.StripeRef(idx).spin.Lock()
    defer g.Unlock()
    try self.GrowWithAllStripes(idx + 1, pool, min_live_needed)
}

ConcurrentTable[K, V].TryGrow(&self, pool: &TrustedPool, min_live_needed: u32): vm.Error!void {
    try self.GrowWithAllStripes(0, pool, min_live_needed)
}

ConcurrentTable[K, V].TryClaimAndWriteSlot(
    &self,
    slot_addr: u64,
    expected_seq: u64,
    key: K,
    val: V,
    key_hash: u64,
    v_off: u64,
    from_tombstone: bool,
): bool {
    ver := (expected_seq >> 2) +% 1
    w_seq := (ver << 2) | u64(SlotTagWriting)
    occ_seq := (ver << 2) | u64(SlotTagOccupied)
    cas := CasSlotSeq(slot_addr, expected_seq, w_seq)
    if !cas.ok {
        return false
    }
    // release; pairs with Acquire fence in GetWithHash/InsertCore/RemoveWithHash
    atomic.Fence(atomic.Release)
    StoreSlotHashRelaxed(slot_addr, key_hash)
    WritePlainToSlot[K](slot_addr, 16, key, self.k_words)
    WritePlainToSlot[V](slot_addr, v_off, val, self.v_words)
    if from_tombstone {
        // acq_rel; pairs with Acquire in Tombstones/InsertCore
        _ = self.tombstone_count.FetchSub(1, atomic.AcqRel)
    }
    // acq_rel; pairs with Acquire in Len/InsertCore
    _ = self.live_count.FetchAdd(1, atomic.AcqRel)
    StoreSlotSeqRelease(slot_addr, occ_seq)
    return true
}

ConcurrentTable[K, V].InsertCore(
    &self,
    pool: &TrustedPool,
    key: K,
    val: V,
    key_hash: u64,
    update_existing: bool,
): vm.Error!(inserted: bool, value: V) {
    sidx := self.LockStripe(key_hash)
    v_off := 16 +% (Trunc[u64](self.k_words) *% 8)
    eq := self.eq_fn

    for {
        var guard := self.StripeRef(sidx).spin.Lock()
        // acquire; pairs with AcqRel CAS in ResizeAllLocked
        cur_gen := self.active_gen.Load(atomic.Acquire)
        desc := self.descs.Get(cur_gen)
        cap := desc.cap
        // acquire; pairs with AcqRel FetchAdd/FetchSub in InsertCore/RemoveWithHash
        live := self.live_count.Load(atomic.Acquire)
        // acquire; pairs with AcqRel/Release in RemoveWithHash/ResizeAllLocked
        tombs := self.tombstone_count.Load(atomic.Acquire)
        if (u64(live) +% u64(tombs) +% 1) *% 2 >= u64(cap) {
            guard.Unlock()
            try self.TryGrow(pool, 1)
            continue
        }

        base := desc.run.Addr()
        mask := u64(cap -% 1)
        start := key_hash & mask
        var first_tomb_addr: u64 = 0
        var first_tomb_seq: u64 = 0
        var step: u32 = 0

        for step < cap {
            slot_idx := (start +% u64(step)) & mask
            slot_addr := base +% (slot_idx *% self.slot_bytes)
            var done_slot := false
            for !done_slot {
                s1 := LoadSlotSeqAcquire(slot_addr)
                tag := Trunc[u8](s1 & 3)
                if tag == SlotTagWriting {
                    atomic.Pause()
                    continue
                }
                if tag == SlotTagEmpty {
                    if first_tomb_addr != 0 {
                        if self.TryClaimAndWriteSlot(first_tomb_addr, first_tomb_seq, key, val, key_hash, v_off, true) {
                            guard.Unlock()
                            return (inserted: true, value: val)
                        }
                        first_tomb_addr = 0
                    }
                    if self.TryClaimAndWriteSlot(slot_addr, s1, key, val, key_hash, v_off, false) {
                        guard.Unlock()
                        return (inserted: true, value: val)
                    }
                    continue
                }
                if tag == SlotTagTombstone {
                    if first_tomb_addr == 0 {
                        first_tomb_addr = slot_addr
                        first_tomb_seq = s1
                    }
                    done_slot = true
                    continue
                }
                h := LoadSlotHashRelaxed(slot_addr)
                if h != key_hash {
                    // acquire; pairs with Release fence before payload writes in writer
                    atomic.Fence(atomic.Acquire)
                    s2 := LoadSlotSeqRelaxed(slot_addr)
                    if s1 != s2 {
                        continue
                    }
                    done_slot = true
                    continue
                }
                k_read := ReadPlainFromSlot[K](slot_addr, 16, self.k_words)
                v_read := ReadPlainFromSlot[V](slot_addr, v_off, self.v_words)
                // acquire; pairs with Release fence before payload writes in writer
                atomic.Fence(atomic.Acquire)
                s2 := LoadSlotSeqRelaxed(slot_addr)
                if s1 != s2 {
                    continue
                }
                if eq(k_read, key) {
                    if !update_existing {
                        guard.Unlock()
                        return (inserted: false, value: v_read)
                    }
                    ver := (s1 >> 2) +% 1
                    w_seq := (ver << 2) | u64(SlotTagWriting)
                    occ_seq := (ver << 2) | u64(SlotTagOccupied)
                    StoreSlotSeqRelaxed(slot_addr, w_seq)
                    // release; pairs with Acquire fence in GetWithHash/InsertCore/RemoveWithHash
                    atomic.Fence(atomic.Release)
                    WritePlainToSlot[V](slot_addr, v_off, val, self.v_words)
                    StoreSlotSeqRelease(slot_addr, occ_seq)
                    guard.Unlock()
                    return (inserted: false, value: val)
                }
                done_slot = true
            }
            step = step +% 1
        }

        if first_tomb_addr != 0 {
            if self.TryClaimAndWriteSlot(first_tomb_addr, first_tomb_seq, key, val, key_hash, v_off, true) {
                guard.Unlock()
                return (inserted: true, value: val)
            }
        }
        guard.Unlock()
        try self.TryGrow(pool, 1)
    }
}

/// Inserts `(key, val)` only if absent using caller-provided `key_hash`; returns `(inserted, winning_value)`.
export ConcurrentTable[K, V].InsertIfAbsentWithHash(&self, pool: &TrustedPool, key: K, val: V, key_hash: u64): vm.Error!(inserted: bool, value: V) {
    return try self.InsertCore(pool, key, val, key_hash, false)
}

/// Inserts or updates `(key, val)` using caller-provided `key_hash`. Returns true if newly inserted, false if updated.
export ConcurrentTable[K, V].InsertWithHash(&self, pool: &TrustedPool, key: K, val: V, key_hash: u64): vm.Error!bool {
    res := try self.InsertCore(pool, key, val, key_hash, true)
    return res.inserted
}

/// Inserts or updates `(key, val)` using the table's hash function. Returns true if newly inserted, false if updated.
export ConcurrentTable[K, V].Insert(&self, pool: &TrustedPool, key: K, val: V): vm.Error!bool {
    hf := self.hash_fn
    return try self.InsertWithHash(pool, key, val, hf(key))
}

/// Inserts `(key, val)` only if absent using the table's hash function; returns `(inserted, winning_value)`.
export ConcurrentTable[K, V].InsertIfAbsent(&self, pool: &TrustedPool, key: K, val: V): vm.Error!(inserted: bool, value: V) {
    hf := self.hash_fn
    return try self.InsertIfAbsentWithHash(pool, key, val, hf(key))
}

/// Returns true iff the bytes of `a` and `b` are equal: V's equality for compare-and-remove, so a V with padding bytes
/// may compare unequal (the cluster's tables hold integer values).
PlainBytesEqual[T: Plain](a: T, b: T): bool {
    return RawPlainBytesEqual[T](a, b)
}

/// Removes `key` (using caller-provided `key_hash`) by overwriting its slot with the dedicated tombstone/free tag (SX8).
/// Returns true iff `key` was present and removed.
export ConcurrentTable[K, V].RemoveWithHash(&self, key: K, key_hash: u64): bool {
    return self.RemoveCore(key, key_hash, none)
}

/// Removes `key` only while it maps to `expected` (F28): of two racing frees of one root, the loser finds a newer
/// value of the same key and leaves it. Returns true iff the entry held `expected` and was removed.
export ConcurrentTable[K, V].CompareAndRemove(&self, key: K, expected: V): bool {
    hf := self.hash_fn
    return self.RemoveCore(key, hf(key), some(expected))
}

/// Tombstones `key`'s slot under its stripe, when `expected` is none or the slot's value equals it; the value is
/// compared after the slot's sequence re-check, so it is the value the stripe protects.
ConcurrentTable[K, V].RemoveCore(&self, key: K, key_hash: u64, expected: ?V): bool {
    sidx := self.LockStripe(key_hash)
    var guard := self.StripeRef(sidx).spin.Lock()
    defer guard.Unlock()

    // acquire; pairs with AcqRel CAS in ResizeAllLocked
    cur_gen := self.active_gen.Load(atomic.Acquire)
    desc := self.descs.Get(cur_gen)
    cap := desc.cap
    if cap == 0 || !bits.IsPowerOfTwo(u64(cap)) {
        return false
    }
    base := desc.run.Addr()
    mask := u64(cap -% 1)
    start := key_hash & mask
    eq := self.eq_fn
    payload_words := self.k_words + self.v_words
    v_off := 16 +% (Trunc[u64](self.k_words) *% 8)

    var step: u32 = 0
    for step < cap {
        slot_idx := (start +% u64(step)) & mask
        slot_addr := base +% (slot_idx *% self.slot_bytes)
        for {
            s1 := LoadSlotSeqAcquire(slot_addr)
            tag := Trunc[u8](s1 & 3)
            if tag == SlotTagWriting {
                atomic.Pause()
                continue
            }
            if tag == SlotTagEmpty {
                return false
            }
            if tag == SlotTagTombstone {
                break
            }
            h := LoadSlotHashRelaxed(slot_addr)
            if h != key_hash {
                // acquire; pairs with Release fence before payload writes in writer
                atomic.Fence(atomic.Acquire)
                s2 := LoadSlotSeqRelaxed(slot_addr)
                if s1 != s2 {
                    continue
                }
                break
            }
            k_read := ReadPlainFromSlot[K](slot_addr, 16, self.k_words)
            v_read := ReadPlainFromSlot[V](slot_addr, v_off, self.v_words)
            // acquire; pairs with Release fence before payload writes in writer
            atomic.Fence(atomic.Acquire)
            s2 := LoadSlotSeqRelaxed(slot_addr)
            if s1 != s2 {
                continue
            }
            if eq(k_read, key) {
                if want := expected {
                    if !PlainBytesEqual[V](v_read, want) {
                        return false
                    }
                }
                ver := (s1 >> 2) +% 1
                w_seq := (ver << 2) | u64(SlotTagWriting)
                tomb_seq := (ver << 2) | u64(SlotTagTombstone)
                StoreSlotSeqRelaxed(slot_addr, w_seq)
                // release; pairs with Acquire fence in GetWithHash/InsertCore/RemoveWithHash
                atomic.Fence(atomic.Release)
                StoreSlotHashRelaxed(slot_addr, 0)
                ZeroSlotPayload(slot_addr, 16, payload_words)
                // acq_rel; pairs with Acquire in Len
                _ = self.live_count.FetchSub(1, atomic.AcqRel)
                // acq_rel; pairs with Acquire in Tombstones
                _ = self.tombstone_count.FetchAdd(1, atomic.AcqRel)
                StoreSlotSeqRelease(slot_addr, tomb_seq)
                return true
            }
            break
        }
        step = step +% 1
    }
    return false
}

/// Removes `key` using the table's hash function, marking its slot with the dedicated tombstone/free tag.
export ConcurrentTable[K, V].Remove(&self, key: K): bool {
    hf := self.hash_fn
    return self.RemoveWithHash(key, hf(key))
}

/// Releases the current active PageRun, writer-stripe PageRun, and the descriptor TrustedTable, leaving any retired tables
/// on TrustedSpace's retired list until cluster Teardown().
export ConcurrentTable[K, V].Release(self, pool: &TrustedPool) {
    ConcurrentTable(
        descs,
        stripes_run,
        active_gen,
        live_count,
        tombstone_count,
        hash_fn,
        eq_fn,
        k_words,
        v_words,
        slot_bytes,
    ) := self
    _ = live_count
    _ = tombstone_count
    _ = hash_fn
    _ = eq_fn
    _ = k_words
    _ = v_words
    _ = slot_bytes
    // acquire; pairs with AcqRel CAS in ResizeAllLocked
    cur_gen := active_gen.Load(atomic.Acquire)
    cur_desc := descs.Get(cur_gen)
    if cur_desc.run.Pages() > 0 {
        pool.FreePages(cur_desc.run) else {}
    }
    if stripes_run.Pages() > 0 {
        pool.FreePages(stripes_run) else {}
    }
    descs.Release()
}
