// Why: profiler consumers need a package root exporting sampling modes, chunked snapshot writers, and layer witnesses.
// What: Layer, SamplerMode, SnapshotWriter, WriteFailed, SnapshotError, and BufferSnapshotWriter.
// How: unites sampler, profile, heap_snapshot, and alloc_tracker modules over oct_heap and oct_exec.

import oct_exec.agents
import oct_exec.ray
import oct_exec.runtime
import oct_front.lumen
import oct_heap.stack
import oct_heap.trace
import oct_heap.walk
import oct_jit.rt
import oct_platform.native
import oct_platform.vm

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + agents.Layer() + ray.Layer() + runtime.Layer() + lumen.Layer() + stack.Layer() + trace.Layer() + walk.Layer() + rt.Layer() + native.Layer() + vm.Layer()
}

/// Sampling mode for `SamplerSession`.
export enum SamplerMode {
    /// Use Windows preemptive carrier suspension when `tid != 0`, falling back to cooperative on Linux/single-thread.
    Auto
    /// Preemptive OS thread suspension (`OpenThread`, `SuspendThread`, `GetThreadContext`, `ResumeThread`).
    Preemptive
    /// Safepoint/poll-driven cooperative sampling (`InterruptSampleBit`).
    Cooperative
}

/// Chunked output sink for `.heapsnapshot` streaming and profile/folded-stack serialization.
export interface SnapshotWriter {
    /// Writes one chunk of UTF-8 JSON or text bytes. Returning `false` aborts streaming cleanly with `WriteFailed`.
    WriteChunk(mut self, chunk: []u8): bool
}

/// Error returned by chunked `.heapsnapshot` streaming.
export error WriteFailed

/// Unified error type for `StreamHeapSnapshot` and `StreamEnvHeapSnapshot`.
export type SnapshotError = WriteFailed | OutOfMemory

/// In-arena `SnapshotWriter` recording both the full concatenated bytes and every individual chunk's byte size.
export view struct BufferSnapshotWriter {
    a: &Arena
    data: List[u8]
    chunk_sizes: List[int]
    fail_after_chunks: int
}

/// Constructs a `BufferSnapshotWriter` backed by `a`.
export BufferSnapshotWriter.New(a: &Arena): BufferSnapshotWriter from a {
    return BufferSnapshotWriter(
        a: a,
        data: List[u8].New(a),
        chunk_sizes: List[int].New(a),
        fail_after_chunks: -1,
    )
}

/// Constructs a `BufferSnapshotWriter` that fails after `limit` chunks (for G1 write-failure testing).
export BufferSnapshotWriter.FailingAfter(a: &Arena, limit: int): BufferSnapshotWriter from a {
    return BufferSnapshotWriter(
        a: a,
        data: List[u8].New(a),
        chunk_sizes: List[int].New(a),
        fail_after_chunks: limit,
    )
}

/// All accumulated output bytes.
export BufferSnapshotWriter.Bytes(&self): []u8 from self {
    return self.data.Items()
}

/// Accumulated output as a `str`.
export BufferSnapshotWriter.AsStr(&self): str from self {
    return str.From(self.data.Items()) else { "" }
}

/// Number of chunks delivered via `WriteChunk`.
export BufferSnapshotWriter.ChunkCount(&self): int {
    return self.chunk_sizes.Len()
}

/// Byte size of each delivered chunk in order.
export BufferSnapshotWriter.ChunkSizes(&self): []int from self {
    return self.chunk_sizes.Items()
}

impl SnapshotWriter for BufferSnapshotWriter {
    WriteChunk(mut self, chunk: []u8): bool {
        if self.fail_after_chunks >= 0 && self.chunk_sizes.Len() >= self.fail_after_chunks {
            return false
        }
        for b in chunk {
            self.data.Push(b) else { return false }
        }
        self.chunk_sizes.Push(chunk.Len()) else { return false }
        return true
    }
}
