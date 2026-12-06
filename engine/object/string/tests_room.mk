// Why: string nursery allocation must acquire fresh nursery blocks seamlessly when an active block fills across thousands of concatenations.
// What: test concatenating 6,000 strings across multiple nursery blocks and verifying the final content.
// How: tracks nursery block consumption across repeated StrHeap.Concat calls inside WithHeap.

import oct_heap.halo
import oct_heap.cx

/// Concatenations in RoomBody: their ropes (32 bytes each) and the flats of each MaxRopeDepth-th step fill several
/// nursery blocks, while every flat stays a nursery cell (at most `halo.MediumMaxBytes`).
const RoomSteps: int = 6000

RoomBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = input
    _ = a
    _ = env
    var want: [RoomSteps]u8 = [0; RoomSteps]
    var acc := try h.NewFlat("a".AsBytes())
    want[0] = 0x61
    var piece: [1]u8 = [0]
    for i in 1..RoomSteps {
        piece[0] = Trunc[u8](0x61 + i % 26)
        want[i] = piece[0]
        acc = try h.Concat(acc, try h.NewFlat(piece[0..1]))
    }
    // The cursors left the first block: the string's cells span several blocks.
    ck.That(h.nursery.BlockCount() > 1 && h.old.BlockCount() == 0 && !halo.CollectionDue(&*h.agent_cx))
    ck.That(CheckString(h.Cells(), acc, none) == cx.CheckPassed)
    // Every byte reads back in order across the blocks.
    var got: [RoomSteps]u8 = [0; RoomSteps]
    read := try ReadAll(mut *h, acc, mut got[0..RoomSteps])
    ck.That((read else { 0 }) == RoomSteps)
    var same := true
    for i in 0..RoomSteps {
        same = same && got[i] == want[i]
    }
    ck.That(same)
}

test "Q-R3: a String heap whose nursery block fills takes a fresh block, so 6,000 concatenations read back whole" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, RoomBody))
}
