// Why: strings moving into shared/public space must be flat or sliced and have all lazy metadata (hash, numeric flags, breadcrumbs) materialized beforehand.
// What: StrHeap.PrepareForPublish, Cells.IsPreparedForPublish, Cells.SliceParent, and Cells.FlatCrumbs.
// How: flattens ropes, resolves thin forwarding, prepares slice parents recursively, caches hash/array-index/canonical-numeric flags, and allocates public pinned breadcrumbs when needed.

import oct_heap.cage

/// Prepares string `idx` for publication:
/// 1. Flattens any rope and resolves any thin forwarding to a flat or slice string (`T15`).
/// 2. For a slice, unthins its parent directly in `OffRef` and prepares the parent (`H2`, `T15`).
/// 3. Computes and caches the string's hash and array-index bit (`FlagHash`, `FlagArrayIndex`).
/// 4. Computes and caches the canonical-numeric bits (`FlagCanonicalNumericComputed`, `FlagCanonicalNumeric`).
/// 5. Builds public pinned breadcrumbs when the flat string needs them (`T13`).
/// Returns the unthinned flat or slice cell index to publish (which replaces any rope/thin field before Step 3/4).
export StrHeap.PrepareForPublish(mut self, idx: u32): OutOfMemory!u32 {
    s := try self.Flattened(idx)
    if s.form == FormSlice {
        cl := self.Cells()
        raw_parent := cl.Ref(s.idx)
        flat_parent := cl.Unthin(raw_parent)
        if raw_parent != flat_parent && (cl.Gc(s.idx) & cage.GcPublic) == 0 {
            _ = self.StoreRef(s.idx, OffRef, flat_parent)
        }
        _ = try self.PrepareForPublish(flat_parent)
    }
    if (self.Cells().Gc(s.idx) & cage.GcPublic) != 0 {
        return s.idx
    }
    if (self.Cells().Flags(s.idx) & FlagHash) == 0 {
        _ = try self.HashOf(s.idx)
    }
    _ = try self.EnsureCanonicalNumeric(s.idx)
    if s.form == FormFlat {
        cl2 := self.Cells()
        if cl2.WantsCrumbs(s.idx) && (cl2.Flags(s.idx) & FlagHasIndex) == 0 {
            if self.BuildCrumbs(s.idx, true) == 0 {
                fail OutOfMemory
            }
        }
    }
    return s.idx
}

/// True when string cell `idx` satisfies H7 Step 1 / T15 readiness (flat or slice, hash & canonical-numeric computed,
/// public-ready breadcrumbs on flat strings, and direct unthinned prepared parent on slices).
export Cells.IsPreparedForPublish(&self, idx: u32): bool {
    form := self.Form(idx)
    if form != FormFlat && form != FormSlice {
        return false
    }
    flags := self.Flags(idx)
    if (flags & (FlagHash | FlagCanonicalNumericComputed)) != (FlagHash | FlagCanonicalNumericComputed) {
        return false
    }
    if form == FormFlat {
        if self.WantsCrumbs(idx) && (flags & FlagHasIndex) == 0 {
            return false
        }
        return true
    }
    parent := self.Ref(idx)
    if self.Form(parent) != FormFlat {
        return false
    }
    return self.IsPreparedForPublish(parent)
}

/// The direct parent cell index of slice `idx`, or `none` if `idx` is not a slice.
export Cells.SliceParent(&self, idx: u32): ?u32 {
    if self.Form(idx) != FormSlice {
        return none
    }
    return some(self.Ref(idx))
}

/// The breadcrumb index cell of flat string `idx` when `FlagHasIndex` is set, else `none`.
export Cells.FlatCrumbs(&self, idx: u32): ?u32 {
    if self.Form(idx) != FormFlat || (self.Flags(idx) & FlagHasIndex) == 0 {
        return none
    }
    crumbs := self.Ref(idx)
    if self.Form(crumbs) == u32(InstanceInternalStringIndex) {
        return some(crumbs)
    }
    return none
}
