// Why: Allocation-light line, pipe-column, trimming, and integer-parsing helpers for `oct_spectrum`.
// What: `BadSeries`, `ScaleError`, `SplitLines`, `SplitPipe`, `Trim`, `ParseCount`, `StartsWith`, `Find`, and `FindFrom`.
// How: Strips underscores from integer counts and avoids dependencies outside the Mk standard library.

// A series file line that is not a point or a fuel row.
error BadSeries

// What the series functions fail with.
type ScaleError = BadSeries | OutOfMemory

// `text`'s lines, without their LF or CRLF.
SplitLines(a: &Arena, text: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    bs := text.AsBytes()
    var pos := 0
    for pos < bs.Len() {
        var end := pos
        for end < bs.Len() && bs[end] != 10 {
            end += 1
        }
        stop := if end > pos && bs[end - 1] == 13 { end - 1 } else { end }
        try out.Push(try a.Fmt("{s}", (s: text[pos..stop])))
        pos = end + 1
    }
    return out
}

// `line`'s pipe-separated columns, trimmed.
SplitPipe(a: &Arena, line: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    bs := line.AsBytes()
    var start := 0
    for i in 0..bs.Len() + 1 {
        if i == bs.Len() || bs[i] == 124 {
            try out.Push(try a.Fmt("{s}", (s: Trim(line[start..i]))))
            start = i + 1
        }
    }
    return out
}

// `s` without leading and trailing spaces, tabs, CRs and LFs.
Trim(s: str): str from s {
    bs := s.AsBytes()
    var lo := 0
    var hi := bs.Len()
    for lo < hi && (bs[lo] == 32 || bs[lo] == 9 || bs[lo] == 13 || bs[lo] == 10) {
        lo += 1
    }
    for hi > lo && (bs[hi - 1] == 32 || bs[hi - 1] == 9 || bs[hi - 1] == 13 || bs[hi - 1] == 10) {
        hi -= 1
    }
    return s[lo..hi]
}

// A non-negative decimal of at most 18 digits, `_` separators allowed.
ParseCount(s: str): ?i64 {
    bs := s.AsBytes()
    if bs.Len() == 0 || bs.Len() > 24 {
        return none
    }
    var v: i64 = 0
    var digits := 0
    for b in bs {
        if b == 95 {
            continue
        }
        if b < 48 || b > 57 || digits == 18 {
            return none
        }
        v = v * 10 + i64(b - 48)
        digits += 1
    }
    return if digits > 0 { some(v) } else { none }
}

// Whether s starts with p, by bytes.
StartsWith(s: str, p: str): bool {
    sb := s.AsBytes()
    pb := p.AsBytes()
    if sb.Len() < pb.Len() {
        return false
    }
    for i in 0..pb.Len() {
        if sb[i] != pb[i] {
            return false
        }
    }
    return true
}

// The first index of `needle` in `s`, or -1.
Find(s: str, needle: str): int {
    return FindFrom(s, needle, 0)
}

// The first index at or after `from` of `needle` in `s`, or -1. Compares bytes, so a UTF-8 text never splits.
FindFrom(s: str, needle: str, from: int): int {
    hb := s.AsBytes()
    nb := needle.AsBytes()
    var i := from
    for i + nb.Len() <= hb.Len() {
        var j := 0
        for j < nb.Len() && hb[i + j] == nb[j] {
            j += 1
        }
        if j == nb.Len() {
            return i
        }
        i += 1
    }
    return -1
}
