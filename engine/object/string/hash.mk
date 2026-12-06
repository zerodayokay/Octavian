// Why: string hashing must compute SipHash-1-3 lazily, recognize array-index and canonical-numeric strings, and cache flags safely.
// What: HashBytes, HashInfo, InfoOfBytes, Cells.CachedInfo, StrHeap.HashOf, IsCanonicalNumericBytes, Cells.IsCanonicalNumericSpan, and StrHeap.EnsureCanonicalNumeric.
// How: caches either the 32-bit SipHash or the u32 array index in word 1 high and caches CanonicalNumericIndexString evaluation in word 0 flags while private.

import oct_base.hash
import oct_base.num
import oct_heap.cage

// HS1: a string's hash is SipHash-1-3 of its bytes keyed by the cluster's secret, truncated to 32 bits and cached in
// word 1 the first time a private string needs it; an array-index string (flag bit 4) caches its integer value there
// instead, and its table hash is that value through HS2's keyed integer mix.

/// HS1 over host bytes, the same value `StrHeap.HashOf` caches for a string of these bytes: one SipHash-1-3 call.
export HashBytes(b: []u8, secret: hash.Secret): u32 {
    return hash.Sip13Bytes(b, secret)
}

/// HS1 over a span of cell bytes, equal to `HashBytes` of the same bytes: one call over the cell's bytes in place.
/// A span HV4 refuses hashes as no bytes (never for a span a string's own fields name).
Cells.HashSpan(&self, s: Span, secret: hash.Secret): u32 {
    b := self.SpanBytes(s) else {
        return hash.Sip13Bytes("".AsBytes(), secret)
    }
    return hash.Sip13Bytes(b, secret)
}

/// The array index a span names, if it is one: an ASCII string of at most ten bytes.
Cells.SpanArrayIndex(&self, s: Span): ?u32 {
    if s.len == 0 || s.len > 10 {
        return none
    }
    b := self.SpanBytes(s) else {
        return none
    }
    return ArrayIndexOf(b)
}

/// The value word 1 caches for a string (HS1): the index of an array-index string, else the hash of its bytes.
export struct HashInfo {
    export field: u32
    export index: bool
}

/// The hash a table keys a string by: the cached hash, or an array index mixed by HS2's keyed integer mix.
export HashInfo.Key(&self, secret: hash.Secret): u32 {
    if self.index {
        return hash.MixU32(self.field, secret)
    }
    return self.field
}

/// HS1 for host bytes: their array index, or their hash.
export InfoOfBytes(b: []u8, secret: hash.Secret): HashInfo {
    if i := ArrayIndexOf(b) {
        return HashInfo(field: i, index: true)
    }
    return HashInfo(field: HashBytes(b, secret), index: false)
}

/// HS1 for a span of cell bytes: as `InfoOfBytes`.
Cells.InfoOfSpan(&self, s: Span, secret: hash.Secret): HashInfo {
    if i := self.SpanArrayIndex(s) {
        return HashInfo(field: i, index: true)
    }
    return HashInfo(field: self.HashSpan(s, secret), index: false)
}

/// The hash information word 1 caches for flat or slice string `idx`, whose `flags` have the hash bit (HS1).
export Cells.CachedInfo(&self, idx: u32, flags: u8): HashInfo {
    return HashInfo(field: self.HashField(idx), index: (flags & FlagArrayIndex) != 0)
}

/// HS1: the hash information of string `idx`, flattening it first (T12: hashing needs its bytes in order) and caching
/// it in word 1 of a private flat or slice string the first time; a public string's was computed at publication.
export StrHeap.HashOf(mut self, idx: u32): OutOfMemory!HashInfo {
    s := try self.Flattened(idx)
    cl := self.Cells()
    flags := cl.Flags(s.idx)
    if (flags & FlagHash) != 0 {
        return cl.CachedInfo(s.idx, flags)
    }
    // INVARIANT T11: a flattened string is flat or a slice, and both have a span.
    info := cl.InfoOfSpan(cl.SpanIn(s).Must(), self.secret)
    if (cl.Gc(s.idx) & cage.GcPublic) == 0 {
        _ = cl.bt.CellStoreRef32(cl.c, s.idx, FixedCellBytes, OffHash, info.field)
        bits_set: u8 = if info.index { FlagHash | FlagArrayIndex } else { FlagHash }
        cl.SetFlags(s.idx, bits_set)
    }
    return info
}

// ECMA-262 7.1.16 CanonicalNumericIndexString (sec-canonicalnumericindexstring)
/// True when host bytes `bytes` represent a canonical numeric index string (including `"-0"`, `"NaN"`, `"Infinity"`,
/// `"-Infinity"`, finite integers and floats whose `Number::toString` matches `bytes`).
export IsCanonicalNumericBytes(bytes: []u8): bool {
    n := bytes.Len()
    if n == 0 {
        return false
    }
    // 1. If argument is "-0", return -0.
    if n == 2 && bytes[0] == 0x2D && bytes[1] == 0x30 {
        return true
    }
    if n > num.NumberStringCap {
        return false
    }
    text := str.From(bytes) else {
        return false
    }
    // 2. Let n be ! ToNumber(argument).
    val := num.StringToNumber(text)
    // 3. If SameValue(! ToString(n), argument) is true, return n.
    var buf: [num.NumberStringCap]u8 = [0; num.NumberStringCap]
    m := num.NumberToStringInto(mut buf, val)
    if m != n {
        return false
    }
    for i in 0..m {
        if buf[i] != bytes[i] {
            return false
        }
    }
    return true
}

/// True when the bytes of flat or slice span `s` represent a canonical numeric index string.
export Cells.IsCanonicalNumericSpan(&self, s: Span): bool {
    if s.len == 0 || s.len > u64(num.NumberStringCap) {
        return false
    }
    b := self.SpanBytes(s) else {
        return false
    }
    return IsCanonicalNumericBytes(b)
}

/// Computes and caches the canonical-numeric bits (bits 6 and 7) on string `idx` while private, or returns
/// the cached value when already computed (or on a public string).
export StrHeap.EnsureCanonicalNumeric(mut self, idx: u32): OutOfMemory!bool {
    s := try self.Flattened(idx)
    cl := self.Cells()
    flags := cl.Flags(s.idx)
    if (flags & FlagCanonicalNumericComputed) != 0 {
        return (flags & FlagCanonicalNumeric) != 0
    }
    // INVARIANT T11: a flattened string is flat or a slice, and both have a span.
    is_num := cl.IsCanonicalNumericSpan(cl.SpanIn(s).Must())
    if (cl.Gc(s.idx) & cage.GcPublic) == 0 {
        bits: u8 = if is_num { FlagCanonicalNumericComputed | FlagCanonicalNumeric } else { FlagCanonicalNumericComputed }
        cl.SetFlags(s.idx, bits)
    }
    return is_num
}
