// Why: ClusterCode needs internal containers for chunks, per-region SharedStubs copies, code-object records, and pre-sized batch scratch state.
// What: InstStubs, InstItem, InstBatch, and InstState.
// How: Holds up to 16 per-region SharedStubs copy descriptors and pre-allocates batch item, target, result, range, and chunk-sized staging buffers prior to locking.

import layout
import oct_heap.trusted
import oct_platform.vm
import masm_x64

// The cluster's `SharedStubs` image (from `SetSharedStubs`) and its copy in each region it uses.
linear struct InstStubs {
    code: HeapList[u8]
    relocs: HeapList[masm_x64.Reloc]
    offsets: HeapList[u32]
    // Granules a copy takes; 0 while no image is set, so no copy is placed.
    granules: int
    // Each copy: its region's base and its own start, `n` of them, one per region (at most 16).
    region: [16]u64
    start: [16]u64
    n: int
}

InstStubs.New(a: &Alloc): InstStubs from a {
    return InstStubs(
        code: HeapList[u8].New(a),
        relocs: HeapList[masm_x64.Reloc].New(a),
        offsets: HeapList[u32].New(a),
        granules: 0,
        region: [0; 16],
        start: [0; 16],
        n: 0,
    )
}

InstStubs.Free(self, a: &Alloc) {
    InstStubs(code, relocs, offsets, granules, region, start, n) := self
    _ = granules
    _ = region
    _ = start
    _ = n
    code.Free(a)
    relocs.Free(a)
    offsets.Free(a)
}

// The start of the copy in the region at `region`, or 0 when the cluster has none there. O(copies), at most 16.
InstStubs.CopyIn(&self, region: u64): u64 {
    for i in 0..self.n {
        if self.region[i] == region {
            return self.start[i]
        }
    }
    return 0
}

// One item of a batch: an object of the batch (`obj` its index) or a `SharedStubs` copy (`obj` -1), where it went, and
// its targets' place in the batch's target list.
struct InstItem {
    obj: int
    kind: u8
    slot: int
    // First granule (the lead granules included) and granules taken.
    g0: int
    gn: int
    lead: int
    start: u64
    length: int
    t0: int
    failed: ?layout.CompileErrorKind
    reservation: ?trusted.CodeObjectReservation
    code_index: u32
}

// The batch in flight: its items, every item's relocation targets, the object results `Placed` shows, its ranges, and the
// staging buffer one contiguous range of a chunk is built in (a chunk's size, so it never grows).
linear struct InstBatch {
    items: HeapList[InstItem]
    order: HeapList[InstOrder]
    targets: HeapList[u64]
    placed: HeapList[InstallPlaced]
    ranges: HeapList[vm.CodeRange]
    staging: HeapList[u8]
    open: bool
    fn_index: ?u32
}

InstBatch.New(a: &Alloc): OutOfMemory!InstBatch from a {
    var staging := HeapList[u8].New(a)
    zero: [64]u8 = [0; 64]
    for _ in 0..vm.CodeChunkBytes / 64 {
        staging.Extend(a, zero[..]) else {
            staging.Free(a)
            fail OutOfMemory
        }
    }
    return InstBatch(
        items: HeapList[InstItem].New(a),
        order: HeapList[InstOrder].New(a),
        targets: HeapList[u64].New(a),
        placed: HeapList[InstallPlaced].New(a),
        ranges: HeapList[vm.CodeRange].New(a),
        staging: staging,
        open: false,
        fn_index: none,
    )
}

InstBatch.Free(self, a: &Alloc) {
    InstBatch(items, order, targets, placed, ranges, staging, open, fn_index) := self
    _ = open
    _ = fn_index
    items.Free(a)
    order.Free(a)
    targets.Free(a)
    placed.Free(a)
    ranges.Free(a)
    staging.Free(a)
}

// The state behind `ClusterCode`.
linear struct InstState {
    chunks: InstChunks
    stubs: InstStubs
    batch: InstBatch
    records: HeapList[CodeObjectRecord]
    cluster_tables: HeapList[u64]
}

InstState.New(a: &Alloc): OutOfMemory!InstState from a {
    batch := try InstBatch.New(a)
    return InstState(
        chunks: InstChunks.New(a),
        stubs: InstStubs.New(a),
        batch: batch,
        records: HeapList[CodeObjectRecord].New(a),
        cluster_tables: HeapList[u64].New(a),
    )
}

InstState.Free(self, a: &Alloc) {
    InstState(chunks, stubs, batch, records, cluster_tables) := self
    chunks.Free(a)
    stubs.Free(a)
    batch.Free(a)
    records.Free(a)
    cluster_tables.Free(a)
}
