// Why: nursery blocks maintain no persistent object-start bitmap, yet heap verification must validate whether any reference pointing into a nursery block lands on a real cell start.
// What: module-private `NurseryIndex` (`New`, `Close`, `Build`, `HasAny`, `IsStart`) and `NurseryHasStartBit`.
// How: runs an arena-backed sizing pass over nursery blocks up to their open cursor or parseable end, recording one 4096-bit start map per nursery block.

import trusted

/// The cell starts of the nursery blocks, which keep no start bits (IM4): the nursery blocks in address order and one
/// 4096-bit map per block, built by a sizing pass before the walk so that a reference into the nursery can be
/// checked against a cell start wherever it points.
linear view struct NurseryIndex {
    blocks: List[u32]
    bits: List[u64]
}

NurseryIndex.New(a: &Arena): NurseryIndex from a {
    return NurseryIndex(blocks: List[u32].New(a), bits: List[u64].New(a))
}

NurseryIndex.Close(self) {
    NurseryIndex(blocks, bits) := self
    _ = blocks.Done()
    _ = bits.Done()
}

/// Sizes each nursery block's cells from its first granule to its parseable end, setting each start's bit. A cell
/// that cannot be sized, or runs past the end, ends that block's index; the walk reports it.
NurseryIndex.Build(mut self, v: &HeapView): OutOfMemory!void {
    n := v.bt.CommittedLen()
    var b: u32 = 0
    for b < n {
        if v.bt.LoadState(b) == trusted.BlockStateNursery {
            try self.AddBlock(v, b)
        }
        b = b +% 1
    }
}

NurseryIndex.HasAny(&self): bool {
    return self.blocks.Len() > 0
}

NurseryIndex.AddBlock(mut self, v: &HeapView, b: u32): OutOfMemory!void {
    slot := self.blocks.Len()
    _ = slot
    try self.blocks.Push(b)
    first := self.bits.Len()
    for _ in 0..Cast[int](trusted.BitmapWordsPerBlock) {
        try self.bits.Push(0)
    }
    base := b *% trusted.GranulesPerBlock
    end := NurseryEnd(v, b)
    words := self.bits.ItemsMut()
    var idx := base
    for idx != end {
        r := ResolveLayout(v, idx, end)
        if r.fault != Fault.None || r.layout.granules > end -% idx {
            return
        }
        g := idx -% base
        words[first + Cast[int](g >> 6)] = words[first + Cast[int](g >> 6)] | (u64(1) << u64(g & 63))
        idx = idx +% r.layout.granules
    }
}

NurseryIndex.AddBlockCached(mut self, v: &HeapView, b: u32, cache: mut ShapeCache): OutOfMemory!int {
    slot := self.blocks.Len()
    try self.blocks.Push(b)
    first := self.bits.Len()
    for _ in 0..Cast[int](trusted.BitmapWordsPerBlock) {
        try self.bits.Push(0)
    }
    base := b *% trusted.GranulesPerBlock
    end := NurseryEnd(v, b)
    words := self.bits.ItemsMut()
    var idx := base
    for idx != end {
        r := ResolveLayoutCached(v, idx, end, mut *cache)
        if r.fault != Fault.None || r.layout.granules > end -% idx {
            return slot
        }
        g := idx -% base
        words[first + Cast[int](g >> 6)] = words[first + Cast[int](g >> 6)] | (u64(1) << u64(g & 63))
        idx = idx +% r.layout.granules
    }
    return slot
}

/// True iff `idx`, in the nursery block at `slot`, is a cell start the sizing pass reached.
NurseryIndex.IsStartInSlot(&self, slot: int, idx: u32): bool {
    g := idx & (trusted.GranulesPerBlock -% 1)
    w := self.bits.Items()[slot * Cast[int](trusted.BitmapWordsPerBlock) + Cast[int](g >> 6)]
    return (w & (u64(1) << u64(g & 63))) != 0
}

/// True iff `idx`, in a nursery block, is a cell start the sizing pass reached.
NurseryIndex.IsStart(&self, idx: u32): bool {
    b := idx >> 12
    blocks := self.blocks.Items()
    var lo := 0
    var hi := blocks.Len()
    for lo < hi {
        mid := lo + ((hi - lo) >> 1)
        if blocks[mid] < b {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    if lo >= blocks.Len() || blocks[lo] != b {
        return false
    }
    return self.IsStartInSlot(lo, idx)
}

/// True iff nursery block `b` carries any object-start bit, which IM4 forbids.
NurseryHasStartBit(v: &HeapView, b: u32): bool {
    var w: u32 = 0
    for w < trusted.BitmapWordsPerBlock {
        if v.bt.StartBitsWord(b, w) != 0 {
            return true
        }
        w = w +% 1
    }
    return false
}
