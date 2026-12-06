// Why: Verifies `CodeMapSnapshot` construction validation and `Lookup` boundary behavior on synthetic ranges.
// What: `SyntheticRanges` helper and two `test` blocks checking every PC inside ranges, adjacent ends, gaps, top-of-address-space ranges, and malformed inputs.
// How: Exercises `CodeMapSnapshot.Of` and `Lookup` directly on a five-range array covering edge alignments and invalid overlaps.

// Synthetic ranges: two adjacent (one past the first's end is the second's start), a gap, a one-byte range, and a
// range ending at the top of the address space.
SyntheticRanges(): [5]CodeRange {
    return [
        CodeRange(start: 0x1000, end: 0x1040, code_index: 7, cluster_id: 1),
        CodeRange(start: 0x1040, end: 0x1047, code_index: 8, cluster_id: 1),
        CodeRange(start: 0x2000, end: 0x2001, code_index: 3, cluster_id: 2),
        CodeRange(start: 0x2100, end: 0x2180, code_index: 9, cluster_id: 2),
        CodeRange(start: 0xFFFF_FFFF_FFFF_FF00, end: 0xFFFF_FFFF_FFFF_FFFF, code_index: 1, cluster_id: 3),
    ]
}

// The index of the range starting exactly at `pc`, or -1.
StartingAt(ranges: []CodeRange, pc: u64): int {
    for i in 0..ranges.Len() {
        if ranges[i].start == pc {
            return i
        }
    }
    return -1
}

SameRange(got: ?CodeRange, want: CodeRange): bool {
    if r := got {
        return r.start == want.start && r.end == want.end && r.code_index == want.code_index && r.cluster_id == want.cluster_id
    }
    return false
}

test "code map: a lookup of every pc of every range and of one past each end (CT8.7)" {
    rs := SyntheticRanges()
    snap := CodeMapSnapshot.Of(rs[..]) else {
        Assert(false)
        return
    }
    Assert(snap.Len() == 5)
    for i in 0..5 {
        r := rs[i]
        var pc := r.start
        for pc < r.end {
            Assert(SameRange(snap.Lookup(pc), r))
            pc += 1
        }
        // One past the end: the next range when it starts there, else no code object.
        next := StartingAt(rs[..], r.end)
        if next >= 0 {
            Assert(SameRange(snap.Lookup(r.end), rs[next]))
        } else {
            Assert(snap.Lookup(r.end).IsNone())
        }
    }
    // Below the first range, inside a gap, and the last pc of the address space.
    Assert(snap.Lookup(0).IsNone())
    Assert(snap.Lookup(0xFFF).IsNone())
    Assert(snap.Lookup(0x1FFF).IsNone())
    Assert(snap.Lookup(0x2001).IsNone())
    Assert(snap.Lookup(0xFFFF_FFFF_FFFF_FFFF).IsNone())
}

test "code map: an empty snapshot finds nothing, and unsorted, overlapping or empty ranges are refused" {
    var none_ranges: [0]CodeRange = []
    empty := CodeMapSnapshot.Of(none_ranges[..]) else {
        Assert(false)
        return
    }
    Assert(empty.Len() == 0 && empty.Lookup(0x1000).IsNone())

    overlap := [
        CodeRange(start: 0x1000, end: 0x1041, code_index: 1, cluster_id: 1),
        CodeRange(start: 0x1040, end: 0x1080, code_index: 2, cluster_id: 1),
    ]
    Assert(CodeMapSnapshot.Of(overlap[..]).IsNone())
    unsorted := [
        CodeRange(start: 0x2000, end: 0x2010, code_index: 1, cluster_id: 1),
        CodeRange(start: 0x1000, end: 0x1010, code_index: 2, cluster_id: 1),
    ]
    Assert(CodeMapSnapshot.Of(unsorted[..]).IsNone())
    zero := [CodeRange(start: 0x1000, end: 0x1000, code_index: 1, cluster_id: 1)]
    Assert(CodeMapSnapshot.Of(zero[..]).IsNone())
}
