// Why: Normalizes, combines, and complements code-point/code-unit range sets for RegExp character classes and escapes.
// What: `MaxUnit`, `MaxCodePoint`, and internal range-set operations (`EscapeTable`, `NormalizeRanges`, `RangesHave`, `IntersectRanges`, `SubtractRanges`, `ComplementRanges`).
// How: Builds sorted, merged inclusive `Range` lists for `\d`, `\w`, `\s`, `.` and set operations before packing into `Program.sets`.

/// The highest unit without `u` or `v`, a UTF-16 code unit.
export const MaxUnit: u32 = 0xFFFF
/// The highest code point, the highest unit with `u` or `v`.
export const MaxCodePoint: u32 = 0x10FFFF

/// ECMA-262 12.2 WhiteSpace and 12.3 LineTerminator, the members of `\s` (22.2.2.9.3), sorted.
const SpaceRanges: [10]Range = [
    Range(lo: 0x09, hi: 0x0D),
    Range(lo: 0x20, hi: 0x20),
    Range(lo: 0xA0, hi: 0xA0),
    Range(lo: 0x1680, hi: 0x1680),
    Range(lo: 0x2000, hi: 0x200A),
    Range(lo: 0x2028, hi: 0x2029),
    Range(lo: 0x202F, hi: 0x202F),
    Range(lo: 0x205F, hi: 0x205F),
    Range(lo: 0x3000, hi: 0x3000),
    Range(lo: 0xFEFF, hi: 0xFEFF),
]

/// The basic word characters, `\w` (22.2.2.9.3 WordCharacters without `u` and `i` together), sorted.
const WordRanges: [4]Range = [
    Range(lo: 0x30, hi: 0x39),
    Range(lo: 0x41, hi: 0x5A),
    Range(lo: 0x5F, hi: 0x5F),
    Range(lo: 0x61, hi: 0x7A),
]

/// `\d`.
const DigitRanges: [1]Range = [Range(lo: 0x30, hi: 0x39)]

/// ECMA-262 12.3 LineTerminator, which `.` without `s` excludes (22.2.2.7 Atom :: `.`), sorted.
const LineRanges: [3]Range = [
    Range(lo: 0x0A, hi: 0x0A),
    Range(lo: 0x0D, hi: 0x0D),
    Range(lo: 0x2028, hi: 0x2029),
]

/// Adds `table`'s ranges to `out`, or with `negate` their complement in 0 .. `max` (`table` sorted and disjoint).
AddTableTo(out: mut List[Range], table: []Range, negate: bool, max: u32): OutOfMemory!void {
    if negate {
        try ComplementRanges(out, table, max)
        return
    }
    for r in table {
        try out.Push(r)
    }
}

/// The basic table of class escape `kind` (`regexp.ClassEscapeKind`'s ordinal: 0 `\d`, 1 `\D`, 2 `\s`, 3 `\S`,
/// 4 `\w`, 5 `\W`), the odd ones its complement.
EscapeTable(kind: u32): []Range {
    if kind < 2 {
        return (&DigitRanges)[..]
    }
    if kind < 4 {
        return (&SpaceRanges)[..]
    }
    return (&WordRanges)[..]
}

/// Adds `.` to `out`: every unit, or every unit but the line terminators without `s`.
AddDotTo(out: mut List[Range], dot_all: bool, max: u32): OutOfMemory!void {
    if dot_all {
        try out.Push(Range(lo: 0, hi: max))
        return
    }
    try AddTableTo(out, (&LineRanges)[..], true, max)
}

RangeLess(a: &Range, b: &Range): bool {
    return a.lo < b.lo
}

/// Sorts `rs` and merges the ranges that overlap or touch.
NormalizeRanges(rs: mut List[Range]) {
    rs.Sort(RangeLess)
    var w := 0
    for i in 0..rs.Len() {
        r := rs[i]
        if w > 0 && r.lo <= rs[w - 1].hi + 1 {
            if r.hi > rs[w - 1].hi {
                rs[w - 1].hi = r.hi
            }
            continue
        }
        rs[w] = r
        w += 1
    }
    rs.Truncate(w)
}

/// True when normalized ranges `rs` hold `c` (binary search).
RangesHave(rs: []Range, c: u32): bool {
    var lo := 0
    var hi := rs.Len()
    for lo < hi {
        mid := lo + (hi - lo) / 2
        r := rs[mid]
        if c < r.lo {
            hi = mid
        } else if c > r.hi {
            lo = mid + 1
        } else {
            return true
        }
    }
    return false
}

/// Appends to `out` the intersection of normalized `a` and `b` (a merge of the two sorted lists).
IntersectRanges(out: mut List[Range], a: []Range, b: []Range): OutOfMemory!void {
    var i := 0
    var j := 0
    for i < a.Len() && j < b.Len() {
        lo := if a[i].lo > b[j].lo { a[i].lo } else { b[j].lo }
        hi := if a[i].hi < b[j].hi { a[i].hi } else { b[j].hi }
        if lo <= hi {
            try out.Push(Range(lo: lo, hi: hi))
        }
        if a[i].hi < b[j].hi {
            i += 1
        } else {
            j += 1
        }
    }
}

/// Appends to `out` the members of normalized `a` that are not in normalized `b`.
SubtractRanges(out: mut List[Range], a: []Range, b: []Range): OutOfMemory!void {
    var j := 0
    for r in a {
        var lo := r.lo
        var open := true
        for j < b.Len() && b[j].hi < lo {
            j += 1
        }
        var k := j
        for open && k < b.Len() && b[k].lo <= r.hi {
            if b[k].lo > lo {
                try out.Push(Range(lo: lo, hi: b[k].lo - 1))
            }
            if b[k].hi >= r.hi {
                open = false
            } else {
                lo = b[k].hi + 1
            }
            k += 1
        }
        if open {
            try out.Push(Range(lo: lo, hi: r.hi))
        }
    }
}

/// Appends to `out` the complement of normalized `a` within 0 .. `max`.
ComplementRanges(out: mut List[Range], a: []Range, max: u32): OutOfMemory!void {
    var next: u32 = 0
    var done := false
    for r in a {
        if r.lo > next {
            try out.Push(Range(lo: next, hi: r.lo - 1))
        }
        if r.hi >= max {
            done = true
            break
        }
        next = r.hi + 1
    }
    if !done && next <= max {
        try out.Push(Range(lo: next, hi: max))
    }
}
