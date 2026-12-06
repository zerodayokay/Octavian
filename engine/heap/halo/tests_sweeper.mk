// Why: line-based Immix sweeping must preserve every live cell's line and conservative spill line across arbitrary cell layouts and stale epoch bytes.
// What: fuzz test target (sweeper) comparing SweepLineMap against an exact mark-bitmap oracle.
// How: decodes fuzz bytes into cell sizes, mark bits, and stale line marks, and asserts every live cell stays covered while unreachable lines become holes.

import std.testing

// The `sweeper` fuzz target: an input lays out one block's cells from its first granule, each marked or
// its first granule, each marked or not, and builds the block's line marks as the marker would (IM5: a cell of at
// most 256 bytes marks its first line, a bigger one every line it overlaps), over a background of stale epochs with
// some stale marks that equal the epoch (IM3's leaked line). The reference model, from the mark bitmap, is the set of
// lines a marked cell occupies. `SweepLineMap` must keep every one of them live (no live cell overwritten), keep no
// other line live but a marked line or the line after a marked run (no leak beyond IM5's rule), and account the
// block's lines and class consistently. The corpus is oct_heap's testdata/fuzz/sweeper/, replayed by `mk test`.

test "sweeper" {
    testing.Fuzz(FuzzSweeper)
}

/// The marked cells' lines and the line marks one input builds.
struct SweepModel {
    marks: [128]u8
    need: [128]bool
}

/// Decodes `data`: byte 0 the epoch (odd, so never 0), then a cell per two bytes: its granules (1 to 32 when the
/// second byte's top bit is clear, else 33 to 288), marked when bit 0 is set, an unmarked cell's first line given a
/// stale mark equal to the epoch when bits 1 and 2 are set.
BuildSweepModel(data: []u8, epoch: u8): SweepModel {
    var m := SweepModel(marks: [0; 128], need: [false; 128])
    for l in 0..128 {
        m.marks[l] = epoch ^ 0x80
    }
    var gran: u32 = 0
    var i := 1
    for i + 1 < data.Len() {
        b1 := data[i]
        b2 := data[i + 1]
        i += 2
        g: u32 = if (b2 & 0x80) != 0 { 33 + u32(b1) } else { 1 + (u32(b1) & 31) }
        if gran + g > GranulesPerBlock {
            break
        }
        first := Cast[int](gran >> 5)
        last := Cast[int]((gran + g - 1) >> 5)
        if (b2 & 1) != 0 {
            for l in first..last + 1 {
                if g > GranulesPerLine || l == first {
                    m.marks[l] = epoch
                }
                m.need[l] = true
            }
        } else if (b2 & 6) == 6 {
            m.marks[first] = epoch
        }
        gran += g
    }
    return m
}

/// Fuzz target body of `sweeper`: no input panics, and every check against the model holds.
FuzzSweeper(data: []u8) {
    if data.Len() == 0 {
        return
    }
    epoch := data[0] | 1
    m := BuildSweepModel(data, epoch)
    ls := SweepLineMap(m.marks[..], epoch)
    var live: u32 = 0
    for l in 0..128 {
        bit := u64(1) << Cast[u64](l & 63)
        w := l >> 6
        hole := (ls.holes[w] & bit) != 0
        spill := (ls.spill[w] & bit) != 0
        // INVARIANT sweeper-fuzz: a line a marked cell occupies is never a hole (IM5, IM6)
        Assert(!m.need[l] || !hole)
        // INVARIANT sweeper-fuzz: a spill line is unmarked and follows a marked line
        Assert(!spill || (m.marks[l] != epoch && l > 0 && m.marks[l - 1] == epoch))
        // INVARIANT sweeper-fuzz: the line after a marked run is a spill line (IM5's conservative rule)
        Assert(!(l > 0 && m.marks[l - 1] == epoch && m.marks[l] != epoch) || spill)
        // INVARIANT sweeper-fuzz: a line is a hole exactly when it is neither marked nor a spill line
        Assert(hole == (m.marks[l] != epoch && !spill))
        if !hole {
            live += 1
        }
    }
    // INVARIANT sweeper-fuzz: the live count and the free lines account for the block's 128 lines
    Assert(live == ls.live && live + ls.FreeLines() == LinesPerBlock)
    cls := ls.Class()
    // INVARIANT sweeper-fuzz: the class follows IM6 from the counts
    Assert((cls == BlockSweep.Free) == (live == 0) && (cls == BlockSweep.Full) == (live == LinesPerBlock))
}
