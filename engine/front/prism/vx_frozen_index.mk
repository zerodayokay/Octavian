// Why: An embedder compiles many modules, often on many threads, against the type summaries of one project. A
// builder holds an arena and a growable list, so it cannot be shared, and rebuilding one per compile repeats the work.
// What: `VxFrozenTypeSummaryIndex`, an immutable index that is `Share`; `VxTypeSummaryIndex.Freeze` makes one and
// `VxTypeSummaryIndex.Over` compiles against one. Also `VxTypeSummaryIndex.Fingerprint`, which covers both layers.
// How: Freezing copies each module's latest summary into the caller's arena, sorted by module id; a lookup is a binary
// search. A builder made by `Over` reads its own entries first and then the frozen base, through the one `GetVxts`
// that resolution, loading and the recorded `VxTypeDeps` all use.

import std.hash

/// An immutable `VxTypeSummaryIndex`: one summary per module id, sorted by id, every byte in the arena given to
/// `VxTypeSummaryIndex.Freeze`. It holds no arena and no growable list, so it is `Share`: build it once, then read it
/// from many compiles on many threads at once. Compile against it through `VxTypeSummaryIndex.Over`.
export view struct VxFrozenTypeSummaryIndex {
    entries: []VxIndexEntry
}

/// Returns the number of modules in `self`.
export VxFrozenTypeSummaryIndex.Len(&self): int {
    return self.entries.Len()
}

/// Returns the `"VXTS"` bytes registered for `module_id`, or `none`. O(log n) comparisons; allocates nothing.
export VxFrozenTypeSummaryIndex.GetVxts(&self, module_id: str): ?[]u8 from self {
    i := self.entries.Search(&module_id, fn(e: &VxIndexEntry, k: &str): bool { return VxCompareUtf8(e.module_id, *k) < 0 })
    if i < self.entries.Len() && self.entries[i].module_id == module_id {
        return some(self.entries[i].vxts)
    }
    return none
}

/// Freezes `self`: copies the summary each module id resolves to (the latest registered, else its base's) into `a`,
/// sorted by module id. `self` stays usable. O(n log n) in the registrations.
export VxTypeSummaryIndex.Freeze(&self, a: &Arena): OutOfMemory!VxFrozenTypeSummaryIndex from a {
    var sub := try a.Sub()
    defer sub.Free()
    // Every registration, the winner of each id first: own entries latest first, then the base's.
    var all := try List[VxIndexEntry].WithCapacity(&sub, self.Len())
    items := self.entries.Items()
    var i := items.Len()
    for i > 0 {
        i -= 1
        try all.Push(items[i])
    }
    if base := self.base {
        for e in base.entries {
            try all.Push(e)
        }
    }
    var sorted := all.Done()
    sorted.SortStableInPlace(fn(x: &VxIndexEntry, y: &VxIndexEntry): bool { return VxCompareUtf8(x.module_id, y.module_id) < 0 })
    var out := try List[VxIndexEntry].WithCapacity(a, sorted.Len())
    for j in 0..sorted.Len() {
        if j > 0 && sorted[j].module_id == sorted[j - 1].module_id {
            continue
        }
        id := try a.Dup(sorted[j].module_id)
        vxts := try a.Slice[u8](sorted[j].vxts.Len())
        vxts.CopyFrom(sorted[j].vxts)
        try out.Push(VxIndexEntry(module_id: id, vxts: vxts[..]))
    }
    return VxFrozenTypeSummaryIndex(entries: out.Done()[..])
}

/// An empty builder over frozen `base`, backed by arena `a`: reads see the summaries it registers itself, latest first,
/// then `base`'s. Each compile, on any thread, can take its own `Over` of one shared base; the base is not copied.
export VxTypeSummaryIndex.Over(a: &Arena, base: &VxFrozenTypeSummaryIndex): VxTypeSummaryIndex from a, base {
    return VxTypeSummaryIndex(a: a, entries: List[VxIndexEntry].New(a), base: some(base))
}

// The index of the smallest own module id above `prev` (any id when `!has_prev`), the latest on ties; -1 when none.
VxNextOwnEntry(items: []VxIndexEntry, has_prev: bool, prev: str): int {
    var best := -1
    for i in 0..items.Len() {
        id := items[i].module_id
        if has_prev && VxCompareUtf8(id, prev) <= 0 {
            continue
        }
        if best < 0 || VxCompareUtf8(id, items[best].module_id) <= 0 {
            best = i
        }
    }
    return best
}

/// Computes a deterministic domain-separated, length-prefixed BLAKE3 fingerprint over every summary `self` resolves
/// to: per module id, the latest registered, else its base's (see `Over`). Order-independent.
export VxTypeSummaryIndex.Fingerprint(&self): [32]u8 {
    items := self.entries.Items()
    var base_entries := items[0..0]
    if base := self.base {
        base_entries = base.entries
    }
    var st := hash.Blake3State.New()
    st.Bytes(VxFingerDomainTag.AsBytes())
    var prev := ""
    var has_prev := false
    var unique_count: u32 = 0
    for {
        own := VxNextOwnEntry(items, has_prev, prev)
        // The base is sorted with one entry per id, so its smallest id above `prev` is the first one there.
        var from_base := if has_prev {
            base_entries.Search(&prev, fn(e: &VxIndexEntry, k: &str): bool { return VxCompareUtf8(e.module_id, *k) <= 0 })
        } else {
            0
        }
        if from_base >= base_entries.Len() {
            from_base = -1
        }
        if own < 0 && from_base < 0 {
            break
        }
        // An own entry wins a tie with the base.
        take_base := from_base >= 0 && (own < 0 || VxCompareUtf8(base_entries[from_base].module_id, items[own].module_id) < 0)
        id := if take_base { base_entries[from_base].module_id } else { items[own].module_id }
        vxts := if take_base { base_entries[from_base].vxts } else { items[own].vxts }
        prev = id
        has_prev = true
        unique_count = unique_count +% 1
        VxHashU32LE(mut st, Trunc[u32](Cast[u64](id.Len())))
        st.Bytes(id.AsBytes())
        VxHashU32LE(mut st, Trunc[u32](Cast[u64](vxts.Len())))
        st.Bytes(vxts)
    }
    VxHashU32LE(mut st, unique_count)
    return st.Sum()
}
