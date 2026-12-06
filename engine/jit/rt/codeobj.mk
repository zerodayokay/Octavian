// Why: Installed JIT code objects need trusted-space metadata descriptors stored separately from executable chunks and the GC cage.
// What: CodeObjectRecord and its Start, End, and MatchesEntryReturn helpers.
// How: Records the code kind, code-table index, owning chunk, 64-byte-aligned offset, byte length, and validated route-3 return offset.

import oct_heap.trusted
import oct_platform.vm

/// One installed code object's record.
export struct CodeObjectRecord {
    /// Its code-object kind, as held by its code-table entry.
    export kind: u8
    /// Its own code-table entry index.
    export code_index: u32
    /// The chunk that holds it.
    export chunk: vm.Chunk
    /// Its offset in the chunk (a multiple of 64 bytes).
    export offset: u32
    /// Its length in bytes.
    export length: u32
    // The emitter's return offset for a checked Win64 route-3 stub. Zero means unadmitted.
    entry_return: u32
}

/// The executable address of the record's first byte, its default entry.
export CodeObjectRecord.Start(&self): u64 {
    return self.chunk.Base() +% u64(self.offset)
}

/// One past the record's last byte.
export CodeObjectRecord.End(&self): u64 {
    return self.Start() +% u64(self.length)
}

CodeObjectRecord.MatchesEntryReturn(&self, pc: u64): bool {
    return self.kind == trusted.CodeKindEntryStub && self.entry_return != 0 && self.entry_return < self.length &&
        pc == self.Start() +% u64(self.entry_return)
}
