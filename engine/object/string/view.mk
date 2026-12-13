// Why: host code and Mk APIs need a safe `str` view of a JS string tied to its root lifetime without copying valid UTF-8.
// What: View, CopyText, and ReplaceLoneSurrogates.
// How: returns a direct zero-copy slice when a flat or slice string already carries FlagUtf8 and passes str.From validation, otherwise copies leaves into the caller Arena replacing lone surrogates with U+FFFD.

import oct_heap.roots

// The Mk-side `str` of a string: valid until the next safepoint, carried by
// the `Ref` that names the string, so a `mut Heap` call while the `str` is live is E0501.

/// U+FFFD's three bytes, which replace each lone surrogate's three.
const Replacement: [3]u8 = [0xEF, 0xBF, 0xBD]

/// T4, T16: string `r` as a `str`. A flat string or a slice whose bytes are valid UTF-8 is viewed in place, with no
/// copy (T4); the view is validated as `str.From` requires, an O(n) scan with no allocation, so a corrupted flag never
/// makes an invalid `str`. A string with lone surrogates is converted into `a`, each lone surrogate replaced by
/// U+FFFD, and a rope's leaves are copied into `a` in order (when a rope is viewed without mutating the heap, its
/// caller flattens it when it holds `mut`).
export View(r: roots.Ref[roots.StrTag], cl: Cells, a: &Arena): OutOfMemory!str from r, cl, a {
    s := cl.Resolve(r.Index())
    utf8 := (cl.Flags(s.idx) & FlagUtf8) != 0
    if utf8 {
        if span := cl.SpanIn(s) {
            if b := cl.SpanBytes(span) {
                v := str.From(b) else {
                    return try CopyText(s.idx, cl, a)
                }
                return v
            }
        }
    }
    return try CopyText(s.idx, cl, a)
}

/// Copies a JS string into the caller's arena for display, replacing lone
/// surrogates. Walk the leaves without flattening into the managed heap.
export CopyText(idx: u32, cl: Cells, a: &Arena): OutOfMemory!str from a {
    s := cl.Resolve(idx).idx
    utf8 := (cl.Flags(s) & FlagUtf8) != 0
    n := Cast[int](cl.ByteLen(s))
    out := try a.Slice[u8](n)
    var at := 0
    var leaves := NewLeaves(s)
    for {
        span := leaves.Next(cl) else {
            break
        }
        k := Cast[int](span.len)
        cl.ReadBytes(span.idx, span.size, span.off, mut out[at..at + k])
        at += k
    }
    if utf8 {
        match str.From(out[0..at]) {
            ok(text) { return text }
            err(_) {}
        }
    }
    ReplaceLoneSurrogates(mut out[0..at])
    // INVARIANT T9: canonical WTF-8 with every lone surrogate replaced is valid UTF-8.
    return str.From(out[0..at]).Must()
}

/// Replaces each lone surrogate's three bytes (ED A0..BF xx) with U+FFFD's, in place: both are three bytes long.
export ReplaceLoneSurrogates(b: mut []u8) {
    var i := 0
    for i + 2 < b.Len() {
        if b[i] == 0xED && b[i + 1] >= 0xA0 {
            b[i] = Replacement[0]
            b[i + 1] = Replacement[1]
            b[i + 2] = Replacement[2]
            i += 3
        } else {
            i += 1
        }
    }
}
