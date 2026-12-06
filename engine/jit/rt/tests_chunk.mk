// Why: Chunk granule bitset allocation needs direct unit tests for first-fit search, word-boundary spanning, and freeing.
// What: Unit test covering InstChunk granule allocation and deallocation.
// How: Exercises InstChunk.Empty() in memory without backing virtual pages to verify bitset runs across 64-bit word boundaries.

// A map with every granule free.
InstTestFreeMap(): InstChunk {
    var c := InstChunk.Empty()
    c.free = InstGranules
    return c
}

test "chunk: first fit finds the first run, across word boundaries, and refuses a run longer than any" {
    var c := InstTestFreeMap()
    Assert(c.FirstFit(1) == 0 && c.FirstFit(InstGranules) == 0 && c.FirstFit(InstGranules + 1) == -1)
    c.Mark(0, 3, true)
    Assert(c.free == InstGranules - 3 && c.FirstFit(1) == 3)
    // Taken: [0, 3) and [60, 70); a run of 57 fits at 3, one of 58 only after 70, across words 0 and 1.
    c.Mark(60, 10, true)
    Assert(c.FirstFit(57) == 3 && c.FirstFit(58) == 70)
    // A whole word taken, then a gap of one granule at 200.
    c.Mark(128, 72, true)
    c.Mark(201, 823, true)
    Assert(c.FirstFit(1) == 3 && c.FirstFit(57) == 3 && c.FirstFit(59) == -1)
    c.Mark(3, 57, true)
    Assert(c.FirstFit(1) == 70 && c.FirstFit(58) == 70 && c.FirstFit(59) == -1)
    c.Mark(70, 58, true)
    Assert(c.FirstFit(1) == 200 && c.FirstFit(2) == -1 && c.free == 1)
    // Freeing gives the granules back in place.
    c.Mark(60, 10, false)
    Assert(c.FirstFit(10) == 60 && c.FirstFit(11) == -1 && c.free == 11)
}
