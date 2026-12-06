// Why: Provides an insertion-order-preserving open-addressed hash table generic over backing storage so the same probe/compaction logic serves arena memory, GC-barriered object stores, and collection cells.
// What: `Layer`, `EmptyBucket`, `TombstoneBucket`, `TableEntry`, `TableStore` interface, table algorithms (`TableLookupIndex`, `TableLookup`, `TableProbeLen`, `TableCompact`, `TableInsert`, `TableDelete`, `TableClear`), `OrderedTable`, and `ArenaTableStore`.
// How: Uses power-of-two linear probing over dense entry slots; when tombstones exceed half of used slots, `TableCompact` slides live entries down in place and reindexes buckets without reallocating.

import hash

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + hash.Layer()
}

/// Sentinel stored in an empty hash bucket slot.
export const EmptyBucket: u32 = 0xFFFF_FFFF

/// Sentinel stored in a deleted hash bucket slot (tombstone).
export const TombstoneBucket: u32 = 0xFFFF_FFFE

/// Key-value pair passed into `TableStore.StoreEntry` and `TableInsert`.
export struct TableEntry[K: Plain, V: Plain] {
    /// Entry key.
    export key: K
    /// Entry value.
    export val: V
}

/// Storage backend interface for `OrderedTable`.
/// Abstracts bucket/entry reads, writes, moves, and growth so `oct_base` can run over
/// arena memory (`ArenaTableStore`), `oct_object` over overflow stores with write barriers
/// with write barriers, and over `Map` / `Set` cells.
export interface TableStore[K: Plain, V: Plain] {
    /// Returns the number of hash bucket slots (always 0 or a power of two >= 8).
    BucketCap(&self): int
    /// Returns the number of entry slots allocated.
    EntryCap(&self): int
    /// Returns the number of currently live entries.
    LiveCount(&self): int
    /// Returns the high-water mark of used entry slots (live + tombstones).
    UsedCount(&self): int
    /// Updates both live and used entry counts.
    SetCounts(mut self, live: int, used: int)

    /// Reads the bucket entry index (or `EmptyBucket` / `TombstoneBucket`) at `bucket`.
    LoadBucket(&self, bucket: int): u32
    /// Writes `val` into hash bucket `bucket`.
    StoreBucket(mut self, bucket: int, val: u32)

    /// Returns true iff entry slot `idx` holds a live entry (not a tombstone).
    EntryAlive(&self, idx: int): bool
    /// Returns the cached 32-bit hash of live entry `idx`.
    EntryHash(&self, idx: int): u32
    /// Returns the key of live entry `idx`.
    EntryKey(&self, idx: int): K
    /// Returns the value of live entry `idx`.
    EntryVal(&self, idx: int): V
    /// Returns true iff live entry `idx`'s key matches `key`.
    KeyMatch(&self, idx: int, key: &K): bool

    /// Writes a new live entry slot's hash, key, and value at `idx`.
    StoreEntry(mut self, idx: int, key_hash: u32, entry: TableEntry[K, V] into self)
    /// Updates the value of an existing live entry at slot `idx`, preserving insertion order.
    UpdateVal(mut self, idx: int, val: V into self)
    /// Marks entry slot `idx` as deleted (tombstone) and clears any retained references.
    ClearEntry(mut self, idx: int)
    /// Moves live entry `src` into `dst` (for in-place compaction) and clears `src`.
    MoveEntry(mut self, dst: int, src: int) *self into self

    /// Allocates staging buffers for growing to `new_entry_cap` entries and `new_bucket_cap` buckets
    /// initialized to `EmptyBucket`, keeping old entries readable until `FinishGrow`.
    BeginGrow(mut self, new_entry_cap: int, new_bucket_cap: int): OutOfMemory!void
    /// Copies live entry `src` from active storage to slot `dst` in the staging grow buffer.
    CopyToGrow(mut self, dst: int, src: int) *self into self
    /// Commits the staging grow buffer as the active storage.
    FinishGrow(mut self)
}

/// Looks up `key` (with caller-supplied `key_hash`) in `s`, returning its value index or `none`.
export TableLookupIndex[K: Plain, V: Plain, S: TableStore[K, V]](s: &S, key: &K, key_hash: u32): ?int {
    bcap := s.BucketCap()
    if bcap == 0 || s.LiveCount() == 0 {
        return none
    }
    mask := bcap - 1
    var b := Cast[int](key_hash) & mask
    for _ in 0..bcap {
        slot := s.LoadBucket(b)
        if slot == EmptyBucket {
            return none
        }
        if slot != TombstoneBucket {
            idx := Cast[int](slot)
            if s.EntryHash(idx) == key_hash && s.KeyMatch(idx, key) {
                return some(idx)
            }
        }
        b = (b + 1) & mask
    }
    return none
}

/// Looks up `key` (with caller-supplied `key_hash`) in `s`, returning its value or `none`.
export TableLookup[K: Plain, V: Plain, S: TableStore[K, V]](s: &S, key: &K, key_hash: u32): ?V from s {
    idx := TableLookupIndex[K, V, S](s, key, key_hash) else { return none }
    return some(s.EntryVal(idx))
}

/// Returns the number of bucket probes needed to resolve `key` (for flooding/load diagnostics).
export TableProbeLen[K: Plain, V: Plain, S: TableStore[K, V]](s: &S, key: &K, key_hash: u32): int {
    bcap := s.BucketCap()
    if bcap == 0 {
        return 0
    }
    mask := bcap - 1
    var b := Cast[int](key_hash) & mask
    var probes := 0
    for _ in 0..bcap {
        probes += 1
        slot := s.LoadBucket(b)
        if slot == EmptyBucket {
            return probes
        }
        if slot != TombstoneBucket {
            idx := Cast[int](slot)
            if s.EntryHash(idx) == key_hash && s.KeyMatch(idx, key) {
                return probes
            }
        }
        b = (b + 1) & mask
    }
    return probes
}

// Rebuilds the bucket index for entries 0..live in-place after compaction.
ReindexBucketsInPlace[K: Plain, V: Plain, S: TableStore[K, V]](s: mut S, live: int) {
    bcap := s.BucketCap()
    for b in 0..bcap {
        s.StoreBucket(b, EmptyBucket)
    }
    mask := bcap - 1
    for idx in 0..live {
        h := s.EntryHash(idx)
        var b := Cast[int](h) & mask
        for {
            if s.LoadBucket(b) == EmptyBucket {
                s.StoreBucket(b, Trunc[u32](idx))
                break
            }
            b = (b + 1) & mask
        }
    }
}

/// Compacts `s` in-place, removing all tombstones while preserving insertion order of live entries.
export TableCompact[K: Plain, V: Plain, S: TableStore[K, V]](s: mut S) *s into s {
    used := s.UsedCount()
    if used == 0 || s.BucketCap() == 0 {
        return
    }
    var dst := 0
    for src in 0..used {
        if s.EntryAlive(src) {
            if dst != src {
                s.MoveEntry(dst, src)
            }
            dst += 1
        }
    }
    s.SetCounts(dst, dst)
    ReindexBucketsInPlace[K, V, S](s, dst)
}

// Grows `s` to (new_entry_cap, new_bucket_cap), compacting tombstones while preserving insertion order.
GrowTable[K: Plain, V: Plain, S: TableStore[K, V]](s: mut S, new_entry_cap: int, new_bucket_cap: int): OutOfMemory!void *s into s {
    try s.BeginGrow(new_entry_cap, new_bucket_cap)
    used := s.UsedCount()
    var dst := 0
    for src in 0..used {
        if s.EntryAlive(src) {
            s.CopyToGrow(dst, src)
            dst += 1
        }
    }
    s.FinishGrow()
    s.SetCounts(dst, dst)
    ReindexBucketsInPlace[K, V, S](s, dst)
}

// Probes for `key` (returns `>= 0` entry index if present), otherwise ensures entry capacity
// via compaction or growth and returns `-1` so the caller can append without `*s into s` aliasing `entry`.
TablePrepareInsert[K: Plain, V: Plain, S: TableStore[K, V]](s: mut S, key: &K, key_hash: u32): OutOfMemory!int *s into s {
    bcap := s.BucketCap()
    if bcap == 0 {
        try GrowTable[K, V, S](s, 4, 8)
        return -1
    }
    mask := bcap - 1
    var b := Cast[int](key_hash) & mask
    for _ in 0..bcap {
        slot := s.LoadBucket(b)
        if slot == EmptyBucket {
            break
        }
        if slot != TombstoneBucket {
            idx := Cast[int](slot)
            if s.EntryHash(idx) == key_hash && s.KeyMatch(idx, key) {
                return idx
            }
        }
        b = (b + 1) & mask
    }
    used := s.UsedCount()
    ecap := s.EntryCap()
    live := s.LiveCount()
    if used >= ecap {
        tombstones := used - live
        if tombstones > 0 && live * 2 <= ecap {
            TableCompact[K, V, S](s)
        } else {
            try GrowTable[K, V, S](s, ecap * 2, bcap * 2)
        }
    }
    return -1
}

// Completes an insert or update once `TablePrepareInsert` has verified or created capacity.
TableCommitInsert[K: Plain, V: Plain, S: TableStore[K, V]](s: mut S, entry: TableEntry[K, V] into s, key_hash: u32, existing_idx: int): bool {
    if existing_idx >= 0 {
        s.UpdateVal(existing_idx, entry.val)
        return false
    }
    bcap := s.BucketCap()
    mask := bcap - 1
    var ins_b := Cast[int](key_hash) & mask
    for _ in 0..bcap {
        slot := s.LoadBucket(ins_b)
        if slot == EmptyBucket || slot == TombstoneBucket {
            break
        }
        ins_b = (ins_b + 1) & mask
    }
    live := s.LiveCount()
    used := s.UsedCount()
    s.StoreEntry(used, key_hash, entry)
    s.StoreBucket(ins_b, Trunc[u32](used))
    s.SetCounts(live + 1, used + 1)
    return true
}

/// Inserts or updates `entry` (`key`, `val`) using caller-supplied `key_hash`.
/// Returns `true` if a new entry was inserted, `false` if an existing entry's value was updated.
/// Preserves insertion order; grows or compacts when entry capacity is reached.
export TableInsert[K: Plain, V: Plain, S: TableStore[K, V]](s: mut S, entry: TableEntry[K, V] into s, key_hash: u32): OutOfMemory!bool *s into s {
    existing := try TablePrepareInsert[K, V, S](s, &entry.key, key_hash)
    return TableCommitInsert[K, V, S](s, entry, key_hash, existing)
}

/// Deletes `key` (with caller-supplied `key_hash`) from `s`, returning the previous value or `none`.
/// Marks the entry and bucket as tombstones and compacts in-place when tombstones exceed 50% of used slots.
export TableDelete[K: Plain, V: Plain, S: TableStore[K, V]](s: mut S, key: &K, key_hash: u32): ?V from s *s into s {
    bcap := s.BucketCap()
    if bcap == 0 || s.LiveCount() == 0 {
        return none
    }
    mask := bcap - 1
    var b := Cast[int](key_hash) & mask
    var found_idx := -1
    var found_bucket := -1
    for _ in 0..bcap {
        slot := s.LoadBucket(b)
        if slot == EmptyBucket {
            return none
        }
        if slot != TombstoneBucket {
            idx := Cast[int](slot)
            if s.EntryHash(idx) == key_hash && s.KeyMatch(idx, key) {
                found_idx = idx
                found_bucket = b
                break
            }
        }
        b = (b + 1) & mask
    }
    if found_idx < 0 {
        return none
    }
    prev_val := s.EntryVal(found_idx)
    s.ClearEntry(found_idx)
    s.StoreBucket(found_bucket, TombstoneBucket)
    new_live := s.LiveCount() - 1
    used := s.UsedCount()
    s.SetCounts(new_live, used)
    // Compact when tombstones > 50% of used entries.
    tombstones := used - new_live
    if used > 0 && tombstones * 2 > used {
        TableCompact[K, V, S](s)
    }
    return some(prev_val)
}

/// Clears all entries and resets buckets in `s` without freeing backing storage.
export TableClear[K: Plain, V: Plain, S: TableStore[K, V]](s: mut S) {
    used := s.UsedCount()
    for i in 0..used {
        if s.EntryAlive(i) {
            s.ClearEntry(i)
        }
    }
    bcap := s.BucketCap()
    for b in 0..bcap {
        s.StoreBucket(b, EmptyBucket)
    }
    s.SetCounts(0, 0)
}

/// Generic ordered hash table preserving insertion order across insertions, deletions, and compactions.
export view struct OrderedTable[K: Plain, V: Plain, S: TableStore[K, V]] {
    /// Underlying table storage backend.
    export store: S
}

/// Wraps `store` as an `OrderedTable`.
export OrderedTable[K, V, S].New(store: S): OrderedTable[K, V, S] {
    return OrderedTable[K, V, S](store: store)
}

/// Returns the number of live entries in the table.
export OrderedTable[K, V, S].Len(&self): int {
    return self.store.LiveCount()
}

/// Returns the high-water mark of used entry slots (live + tombstones).
export OrderedTable[K, V, S].Used(&self): int {
    return self.store.UsedCount()
}

/// Looks up `key` with caller-supplied `key_hash`.
export OrderedTable[K, V, S].Get(&self, key: &K, key_hash: u32): ?V from self {
    return TableLookup[K, V, S](&self.store, key, key_hash)
}

/// Returns true iff `key` (with `key_hash`) is present in the table.
export OrderedTable[K, V, S].Contains(&self, key: &K, key_hash: u32): bool {
    return TableLookupIndex[K, V, S](&self.store, key, key_hash).IsSome()
}

/// Returns the bucket probe count for `key` (with `key_hash`).
export OrderedTable[K, V, S].ProbeLen(&self, key: &K, key_hash: u32): int {
    return TableProbeLen[K, V, S](&self.store, key, key_hash)
}

/// Inserts or updates `(key, val)` using `key_hash`; returns true if a new entry was added.
export OrderedTable[K, V, S].Set(mut self, entry: TableEntry[K, V] into self, key_hash: u32): OutOfMemory!bool *self into self {
    existing := try TablePrepareInsert[K, V, S](mut self.store, &entry.key, key_hash)
    return TableCommitInsert[K, V, S](mut self.store, entry, key_hash, existing)
}

/// Deletes `key` using `key_hash`; returns its previous value or `none`.
export OrderedTable[K, V, S].Delete(mut self, key: &K, key_hash: u32): ?V from self *self into self {
    return TableDelete[K, V, S](mut self.store, key, key_hash)
}

/// Compacts tombstones in-place while preserving insertion order.
export OrderedTable[K, V, S].Compact(mut self) *self into self {
    TableCompact[K, V, S](mut self.store)
}

/// Clears all entries while retaining capacity.
export OrderedTable[K, V, S].Clear(mut self) {
    TableClear[K, V, S](mut self.store)
}

/// Returns the `(key, val)` pair at raw slot `idx` if `idx` is in bounds and live, else `none`.
export OrderedTable[K, V, S].EntryAt(&self, idx: int): ?(key: K, val: V) {
    if idx < 0 || idx >= self.store.UsedCount() || !self.store.EntryAlive(idx) {
        return none
    }
    return some((key: self.store.EntryKey(idx), val: self.store.EntryVal(idx)))
}

// Entry record stored in ArenaTableStore.
struct ArenaEntry[K: Plain + Eq, V: Plain] {
    hash: u32
    key: K
    val: V
}

/// Arena-backed implementation of `TableStore[K, V]` for plain keys and values.
/// Keeps two alternating `List` banks created upfront (allocating nothing until first grow)
/// so staging growth never stores fresh arena loans back into `self`.
export view struct ArenaTableStore[K: Plain + Eq, V: Plain] {
    entries_a: List[?ArenaEntry[K, V]]
    entries_b: List[?ArenaEntry[K, V]]
    buckets_a: List[u32]
    buckets_b: List[u32]
    bank: int
    live: int
    used: int
}

/// Constructs an empty `ArenaTableStore` backed by `a`.
export ArenaTableStore[K, V].New(a: &Arena): ArenaTableStore[K, V] {
    return ArenaTableStore[K, V](
        entries_a: List[?ArenaEntry[K, V]].New(a),
        entries_b: List[?ArenaEntry[K, V]].New(a),
        buckets_a: List[u32].New(a),
        buckets_b: List[u32].New(a),
        bank: 0,
        live: 0,
        used: 0,
    )
}

impl[K: Plain + Eq, V: Plain] TableStore[K, V] for ArenaTableStore[K, V] {
    BucketCap(&self): int {
        return if self.bank == 0 { self.buckets_a.Len() } else { self.buckets_b.Len() }
    }

    EntryCap(&self): int {
        return if self.bank == 0 { self.entries_a.Len() } else { self.entries_b.Len() }
    }

    LiveCount(&self): int {
        return self.live
    }

    UsedCount(&self): int {
        return self.used
    }

    SetCounts(mut self, live: int, used: int) {
        self.live = live
        self.used = used
    }

    LoadBucket(&self, bucket: int): u32 {
        return if self.bank == 0 { self.buckets_a.Items()[bucket] } else { self.buckets_b.Items()[bucket] }
    }

    StoreBucket(mut self, bucket: int, val: u32) {
        if self.bank == 0 {
            self.buckets_a.ItemsMut()[bucket] = val
        } else {
            self.buckets_b.ItemsMut()[bucket] = val
        }
    }

    EntryAlive(&self, idx: int): bool {
        return if self.bank == 0 { self.entries_a.Items()[idx].IsSome() } else { self.entries_b.Items()[idx].IsSome() }
    }

    EntryHash(&self, idx: int): u32 {
        e := if self.bank == 0 { self.entries_a.Items()[idx] } else { self.entries_b.Items()[idx] }
        if ent := e {
            return ent.hash
        }
        return 0
    }

    EntryKey(&self, idx: int): K {
        e := if self.bank == 0 { self.entries_a.Items()[idx] } else { self.entries_b.Items()[idx] }
        // INVARIANT coll-entry: TableStore.EntryKey is called only for live entry slots
        return e.Must().key
    }

    EntryVal(&self, idx: int): V {
        e := if self.bank == 0 { self.entries_a.Items()[idx] } else { self.entries_b.Items()[idx] }
        // INVARIANT coll-entry: TableStore.EntryVal is called only for live entry slots
        return e.Must().val
    }

    KeyMatch(&self, idx: int, key: &K): bool {
        e := if self.bank == 0 { self.entries_a.Items()[idx] } else { self.entries_b.Items()[idx] }
        if ent := e {
            return ent.key.Eq(key)
        }
        return false
    }

    StoreEntry(mut self, idx: int, key_hash: u32, entry: TableEntry[K, V] into self) {
        ent := some(ArenaEntry[K, V](hash: key_hash, key: entry.key, val: entry.val))
        if self.bank == 0 {
            self.entries_a.ItemsMut()[idx] = ent
        } else {
            self.entries_b.ItemsMut()[idx] = ent
        }
    }

    UpdateVal(mut self, idx: int, val: V into self) {
        if self.bank == 0 {
            if ent := mut self.entries_a.ItemsMut()[idx] {
                ent.val = val
            }
        } else {
            if ent := mut self.entries_b.ItemsMut()[idx] {
                ent.val = val
            }
        }
    }

    ClearEntry(mut self, idx: int) {
        if self.bank == 0 {
            self.entries_a.ItemsMut()[idx] = none
        } else {
            self.entries_b.ItemsMut()[idx] = none
        }
    }

    MoveEntry(mut self, dst: int, src: int) *self into self {
        if self.bank == 0 {
            item := self.entries_a.Items()[src]
            self.entries_a.ItemsMut()[dst] = item
            self.entries_a.ItemsMut()[src] = none
        } else {
            item := self.entries_b.Items()[src]
            self.entries_b.ItemsMut()[dst] = item
            self.entries_b.ItemsMut()[src] = none
        }
    }

    BeginGrow(mut self, new_entry_cap: int, new_bucket_cap: int): OutOfMemory!void {
        if self.bank == 0 {
            self.entries_b.Clear()
            for _ in 0..new_entry_cap {
                try self.entries_b.Push(none)
            }
            self.buckets_b.Clear()
            for _ in 0..new_bucket_cap {
                try self.buckets_b.Push(EmptyBucket)
            }
        } else {
            self.entries_a.Clear()
            for _ in 0..new_entry_cap {
                try self.entries_a.Push(none)
            }
            self.buckets_a.Clear()
            for _ in 0..new_bucket_cap {
                try self.buckets_a.Push(EmptyBucket)
            }
        }
    }

    CopyToGrow(mut self, dst: int, src: int) *self into self {
        if self.bank == 0 {
            self.entries_b.ItemsMut()[dst] = self.entries_a.Items()[src]
        } else {
            self.entries_a.ItemsMut()[dst] = self.entries_b.Items()[src]
        }
    }

    FinishGrow(mut self) {
        if self.bank == 0 {
            self.entries_a.Clear()
            self.buckets_a.Clear()
            self.bank = 1
        } else {
            self.entries_b.Clear()
            self.buckets_b.Clear()
            self.bank = 0
        }
    }
}
