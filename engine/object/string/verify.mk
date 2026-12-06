// Why: the heap verifier needs cell-level checks for WTF-8 validity, string length limits, form invariants, breadcrumbs, atoms, and publication readiness.
// What: T9Failed..T15Failed, CheckString, and CheckPublishedString.
// How: validates flat, rope, slice, and thin cells against canonical WTF-8 summaries, byte/unit limits, breadcrumb offsets, and public-cell requirements.

import oct_base.hash
import oct_heap.cage
import oct_heap.cx
import tuning

// String cell verification checks: `CheckString` reports the first invariant a string cell
// breaks, as `cx.InvariantCode('T', n)`. Note: because a verification hook
// receives only an opaque context word without exposing `Cells`, these checks take `Cells` directly.

/// The code for a cell that breaks T9 (canonical WTF-8, and flags that agree with the bytes).
export const T9Failed: u32 = cx.InvariantCode(0x54, 9)
/// The code for a cell that breaks T10 (the length limit, and a size that agrees with the length).
export const T10Failed: u32 = cx.InvariantCode(0x54, 10)
/// The code for a cell that breaks T11 (the forms' structure).
export const T11Failed: u32 = cx.InvariantCode(0x54, 11)
/// The code for a cell that breaks T12 (no rope hashed, interned or past the depth limit).
export const T12Failed: u32 = cx.InvariantCode(0x54, 12)
/// The code for a cell that breaks T13 (breadcrumbs agree with the bytes; a public string has them when it needs them).
export const T13Failed: u32 = cx.InvariantCode(0x54, 13)
/// The code for a cell that breaks T14 (an atom is flat, public, pinned and hashed, with the hash of its bytes).
export const T14Failed: u32 = cx.InvariantCode(0x54, 14)
/// The code for a cell that breaks T15 (published string must be unthinned flat/slice with hash, canonical-numeric, and public parent/crumbs).
export const T15Failed: u32 = cx.InvariantCode(0x54, 15)

/// HV1-lite's string checks on cell `idx` (T9 to T14): `cx.CheckPassed` for a sound string or a cell that is not one.
/// `secret`, when given, is the cluster's, and a cached hash is recomputed against it (HS1).
export CheckString(cl: Cells, idx: u32, secret: ?hash.Secret): u32 {
    form := cl.Form(idx)
    if form == FormRope {
        return CheckRope(cl, idx)
    }
    if form == FormSlice {
        return CheckSlice(cl, idx, secret)
    }
    if form == FormThin {
        return CheckThin(cl, idx)
    }
    if form == FormFlat {
        return CheckFlat(cl, idx, secret)
    }
    return cx.CheckPassed
}

/// T10, T9, T13 and T14 on a flat string.
CheckFlat(cl: Cells, idx: u32, secret: ?hash.Secret): u32 {
    flags := cl.Flags(idx)
    if u64(cl.Units(idx)) > tuning.StringMaxUnits {
        return T10Failed
    }
    span := cl.FlatSpan(idx)
    if !cl.ValidSpan(span) || !FlagsAgree(cl.SummarizeSpan(span), flags, u64(cl.Units(idx))) {
        return T9Failed
    }
    if !cl.CanonicalNumericAgrees(span, flags) {
        return T9Failed
    }
    if !cl.CrumbsAgree(idx) {
        return T13Failed
    }
    if !cl.HashAgrees(idx, span, secret) {
        return T14Failed
    }
    if (flags & FlagAtom) != 0 {
        gc := cl.Gc(idx)
        if (gc & (cage.GcPublic | cage.GcPinned)) != (cage.GcPublic | cage.GcPinned) || (flags & FlagHash) == 0 {
            return T14Failed
        }
    }
    return cx.CheckPassed
}

/// The flags agree with the bytes: the UTF-16 length exactly, and each of the all-ASCII and valid-UTF-8 flags only
/// on bytes that earn it. A slice inherits its parent's flags in O(1), so a flag may be missing where the bytes would
/// earn it (conservatively unflagged takes a slower path, never a wrong one).
FlagsAgree(sum: Summary, flags: u8, units: u64): bool {
    if sum.units != units {
        return false
    }
    return (sum.ascii || (flags & FlagAscii) == 0) && (sum.utf8 || (flags & FlagUtf8) == 0)
}

/// T13: a flat string's breadcrumbs, when it has them, are the ones its bytes give; a public string that needs them
/// has them (T13, T15).
Cells.CrumbsAgree(&self, idx: u32): bool {
    flags := self.Flags(idx)
    if (flags & FlagHasIndex) == 0 {
        return (self.Gc(idx) & cage.GcPublic) == 0 || !self.WantsCrumbs(idx)
    }
    crumbs := self.Ref(idx)
    if self.Form(crumbs) != u32(InstanceInternalStringIndex) || (flags & FlagAscii) != 0 {
        return false
    }
    count := CrumbCount(u64(self.Units(idx)))
    size := IndexCellSize(count)
    if u64(self.bt.CellLoadRef32(self.c, crumbs, size, 8)) != (count +% 1) >> 1 {
        return false
    }
    var scan := self.ScanCrumbs(idx)
    for {
        batch := scan.Next(*self) else {
            break
        }
        for j in 0..batch.count {
            if self.bt.CellLoadRef32(self.c, crumbs, size, OffCrumbs +% ((batch.first +% j) << 2)) != scan.At(j) {
                return false
            }
        }
    }
    return scan.Done()
}

/// HS1 and T14: a cached hash is the hash of the bytes under the cluster's secret, and an array-index string caches
/// its index (checked only when the secret is given).
Cells.HashAgrees(&self, idx: u32, span: Span, secret: ?hash.Secret): bool {
    flags := self.Flags(idx)
    if (flags & FlagHash) == 0 {
        return (flags & FlagArrayIndex) == 0
    }
    k := secret else {
        return true
    }
    info := self.InfoOfSpan(span, k)
    return info.field == self.HashField(idx) && info.index == ((flags & FlagArrayIndex) != 0)
}

/// T11 and T12 on a rope: both children are strings and add up to it; it is not hashed, interned or public (T15),
/// and no deeper than T11's limit; T9: it claims no ASCII or UTF-8 flag both children do not hold.
CheckRope(cl: Cells, idx: u32): u32 {
    flags := cl.Flags(idx)
    depth := cl.Depth(idx)
    if (flags & (FlagHash | FlagAtom)) != 0 || depth == 0 || depth > tuning.MaxRopeDepth {
        return T12Failed
    }
    l := cl.Ref(idx)
    r := cl.Word3(idx)
    if !IsStringForm(cl.Form(l)) || !IsStringForm(cl.Form(r)) || (cl.Gc(idx) & cage.GcPublic) != 0 {
        return T11Failed
    }
    if cl.Depth(l) >= depth || cl.Depth(r) >= depth {
        return T11Failed
    }
    units := u64(cl.Units(l)) +% u64(cl.Units(r))
    bytes := u64(cl.ByteLen(l)) +% u64(cl.ByteLen(r))
    if units != u64(cl.Units(idx)) || bytes != u64(cl.ByteLen(idx)) {
        return T11Failed
    }
    if units > tuning.StringMaxUnits {
        return T10Failed
    }
    both := cl.Flags(cl.Unthin(l)) & cl.Flags(cl.Unthin(r))
    if (flags & (FlagAscii | FlagUtf8) & ~both) != 0 {
        return T9Failed
    }
    return cx.CheckPassed
}

/// T11 on a slice: its parent is flat (or interned since, forwarding to its atom) and holds its range, and it is long
/// enough to share; T9: its bytes are canonical and its flags earned; T13 and T14: it keeps no breadcrumbs, is no
/// atom, and a hash it cached is its bytes' (HS1).
CheckSlice(cl: Cells, idx: u32, secret: ?hash.Secret): u32 {
    parent := cl.Unthin(cl.Ref(idx))
    if cl.Form(parent) != FormFlat {
        return T11Failed
    }
    boff := u64(cl.Word3(idx))
    uoff := u64(cl.Word3Hi(idx))
    bytes := u64(cl.ByteLen(idx))
    units := u64(cl.Units(idx))
    if bytes < tuning.SliceMinBytes || boff +% bytes > u64(cl.ByteLen(parent)) || uoff +% units > u64(cl.Units(parent)) {
        return T11Failed
    }
    // INVARIANT T11: `idx` is a slice (the caller read its form), and a slice has a span.
    span := cl.SpanIn(Resolved(idx: idx, form: FormSlice)).Must()
    flags := cl.Flags(idx)
    if !cl.ValidSpan(span) || !FlagsAgree(cl.SummarizeSpan(span), flags, units) {
        return T9Failed
    }
    if !cl.CanonicalNumericAgrees(span, flags) {
        return T9Failed
    }
    if (flags & FlagHasIndex) != 0 {
        return T13Failed
    }
    if (flags & FlagAtom) != 0 || !cl.HashAgrees(idx, span, secret) {
        return T14Failed
    }
    return cx.CheckPassed
}

/// T11 on a thin string: it forwards to a flat string (directly, or through its flat target interned since, T14),
/// keeps a size of whole granules no smaller than a rope's, and, being private, was never published (T15).
CheckThin(cl: Cells, idx: u32): u32 {
    size := u64(cl.Word3(idx))
    if cl.Form(cl.Unthin(idx)) != FormFlat || size < FixedCellBytes || (size & 7) != 0 || (cl.Gc(idx) & cage.GcPublic) != 0 {
        return T11Failed
    }
    return cx.CheckPassed
}

/// Canonical numeric bits agree with the span's bytes when computed; `FlagCanonicalNumeric` never appears
/// without `FlagCanonicalNumericComputed`.
Cells.CanonicalNumericAgrees(&self, span: Span, flags: u8): bool {
    if (flags & FlagCanonicalNumericComputed) == 0 {
        return (flags & FlagCanonicalNumeric) == 0
    }
    return ((flags & FlagCanonicalNumeric) != 0) == self.IsCanonicalNumericSpan(span)
}

/// Public-string verification check: runs T9-T14 via `CheckString`, and for any public string additionally checks
/// that it is unthinned flat or slice with hash and canonical-numeric bits already set and public breadcrumbs/parent.
export CheckPublishedString(cl: Cells, idx: u32, secret: ?hash.Secret): u32 {
    base := CheckString(cl, idx, secret)
    if base != cx.CheckPassed {
        return base
    }
    form := cl.Form(idx)
    if !IsStringForm(form) {
        return cx.CheckPassed
    }
    if (cl.Gc(idx) & cage.GcPublic) == 0 {
        return cx.CheckPassed
    }
    if form != FormFlat && form != FormSlice {
        return T15Failed
    }
    flags := cl.Flags(idx)
    if (flags & (FlagHash | FlagCanonicalNumericComputed)) != (FlagHash | FlagCanonicalNumericComputed) {
        return T15Failed
    }
    if form == FormFlat {
        if cl.WantsCrumbs(idx) && (flags & FlagHasIndex) == 0 {
            return T13Failed
        }
        if (flags & FlagHasIndex) != 0 {
            crumbs := cl.Ref(idx)
            if (cl.Gc(crumbs) & (cage.GcPublic | cage.GcPinned)) != (cage.GcPublic | cage.GcPinned) {
                return T15Failed
            }
        }
    } else {
        // Slice: parent must be an already-public flat string (never thin or private).
        parent := cl.Ref(idx)
        if cl.Form(parent) != FormFlat || (cl.Gc(parent) & cage.GcPublic) == 0 {
            return T15Failed
        }
    }
    return cx.CheckPassed
}
