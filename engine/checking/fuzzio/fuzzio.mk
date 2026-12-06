// Why: Fuzzilli REPRL fuzzing needs wire codecs, SHM coverage bitmaps, output buffers, crash history rings, and reset policy.
// What: FuzzIoSentinel, REPRL fd/size constants, EncodeHelo/VerifyHelo, EncodeExecCommand/DecodeExecCommand, EncodeStatus/DecodeStatus, ReprlPhase, ReprlResetPolicy, ShmCoverage, FuzzOutBuffer, RingScript, and ScriptRing.
// How: implements the REPRL protocol state machine and bounded arena-backed coverage and replay buffers with zero unsafe.

import oct_base.bits
import oct_platform.native

// OCT: POSIX fd 100..103 / `/dev/shm` OS mapping primitives live in `oct_platform.native`.
// This module implements the pure-Mk REPRL protocol state machine, framing codec,
// Fuzzilli SHM coverage bitmap (`SHM_SIZE = 0x200000`), `FUZZILLI_PRINT` buffer, 1,000-entry crash-replay ring,
// and cluster reset controller over `oct_platform.native`.

/// Sentinel identifying `oct_checking.fuzzio` in checking binaries.
export const FuzzIoSentinel: str = "OCT_CHECKING_FUZZIO_L3_56"

/// POSIX REPRL control-input file descriptor (parent -> child).
export const ReprlCtrlInFd: u32 = 100
/// POSIX REPRL control-output file descriptor (child -> parent).
export const ReprlCtrlOutFd: u32 = 101
/// POSIX REPRL script-data shared mapping file descriptor.
export const ReprlDataFd: u32 = 102
/// POSIX REPRL fuzz-output shared mapping file descriptor.
export const ReprlFuzzOutFd: u32 = 103

/// Fuzzilli shared-memory coverage region byte size (0x200000 = 2 MiB).
export const ShmSize: int = 0x200000
/// Byte size of the leading `u32` edge count in Fuzzilli's coverage region.
export const ShmHeaderBytes: int = 4

/// Default cluster reset interval before multi-agent support.
export const ClusterResetIntervalPreL6: u64 = 100
/// Cluster reset interval for multi-agent fuzzing.
export const ClusterResetIntervalL6: u64 = 1000
/// Maximum number of recent scripts retained in the crash-reproduction history ring.
export const ScriptRingCapacity: int = 1000

/// Layer witness connecting `oct_platform.native` and `oct_base.bits`.
export Layer(): int {
    return 1 + native.Layer() + bits.Layer()
}

/// Returns the 4-byte `"HELO"` handshake frame written on fd 101 and expected back on fd 100.
export EncodeHelo(): [4]u8 {
    return [0x48, 0x45, 0x4C, 0x4F]
}

/// Verifies that `buf` begins with the 4-byte `"HELO"` handshake reply (G1).
export VerifyHelo(buf: []u8): bool {
    if buf.Len() != 4 {
        return false
    }
    return buf[0] == 0x48 && buf[1] == 0x45 && buf[2] == 0x4C && buf[3] == 0x4F
}

/// Encodes a 12-byte REPRL `"exec"` command frame (`"exec"` + 8-byte little-endian script size).
export EncodeExecCommand(script_size: u64): [12]u8 {
    return [
        0x65, 0x78, 0x65, 0x63,
        Trunc[u8](script_size & 0xFF),
        Trunc[u8]((script_size >> 8) & 0xFF),
        Trunc[u8]((script_size >> 16) & 0xFF),
        Trunc[u8]((script_size >> 24) & 0xFF),
        Trunc[u8]((script_size >> 32) & 0xFF),
        Trunc[u8]((script_size >> 40) & 0xFF),
        Trunc[u8]((script_size >> 48) & 0xFF),
        Trunc[u8]((script_size >> 56) & 0xFF),
    ]
}

/// Decodes a 12-byte REPRL `"exec"` command frame, returning the script byte size or `none` if malformed (G1).
export DecodeExecCommand(buf: []u8): ?u64 {
    if buf.Len() != 12 {
        return none
    }
    if buf[0] != 0x65 || buf[1] != 0x78 || buf[2] != 0x65 || buf[3] != 0x63 {
        return none
    }
    return bits.ReadU64LE(buf, 4)
}

/// Encodes a 4-byte REPRL execution status word (masked to 16 bits per `libreprl`).
export EncodeStatus(status: u32): [4]u8 {
    masked := status & 0xFFFF
    return [
        Trunc[u8](masked & 0xFF),
        Trunc[u8]((masked >> 8) & 0xFF),
        0,
        0,
    ]
}

/// Decodes a 4-byte REPRL execution status word (masked to 16 bits), or `none` on wrong length (G1).
export DecodeStatus(buf: []u8): ?u32 {
    if buf.Len() != 4 {
        return none
    }
    raw := bits.ReadU32LE(buf, 0) else {
        return none
    }
    return some(raw & 0xFFFF)
}

/// Lifecycle phase of a REPRL child session.
export enum ReprlPhase {
    /// Before `"HELO"` handshake.
    Init
    /// Handshake completed; ready to accept `"exec"`.
    Ready
    /// Protocol error or EOF observed.
    Closed
}

/// Tracks / cluster renewal policy across REPRL executions.
export struct ReprlResetPolicy {
    /// Maximum executions before forcing cluster recreation (0 = recreate every execution).
    export interval: u64
    /// Executions completed in the current cluster.
    export execs_in_cluster: u64
    /// Total executions completed across the REPRL child's lifetime.
    export total_execs: u64
    /// True if the previous execution modified a cluster-wide setting.
    export cluster_tainted: bool
    /// Total cluster renewals performed.
    export cluster_resets: u64
}

/// Creates a new `ReprlResetPolicy` with renewal interval `interval` (e.g. 1, 100, or 1000).
export ReprlResetPolicy.New(interval: u64): ReprlResetPolicy {
    return ReprlResetPolicy(
        interval: interval,
        execs_in_cluster: 0,
        total_execs: 0,
        cluster_tainted: false,
        cluster_resets: 0,
    )
}

/// Marks the current cluster as having had a cluster-wide setting mutated (forces renewal before next exec).
export ReprlResetPolicy.MarkClusterTainted(mut self) {
    self.cluster_tainted = true
}

/// Records completion of one execution and reports whether the cluster must be recreated before the next one.
export ReprlResetPolicy.FinishExecution(mut self): bool {
    self.execs_in_cluster += 1
    self.total_execs += 1
    need_reset := self.cluster_tainted || self.interval == 0 || self.execs_in_cluster >= self.interval
    if need_reset {
        self.execs_in_cluster = 0
        self.cluster_tainted = false
        self.cluster_resets += 1
    }
    return need_reset
}

/// Fuzzilli-compatible coverage bitmap (`u32` edge count at bytes 0..4 followed by bit-packed edge flags).
export view struct ShmCoverage {
    buf: mut []u8
}

/// Allocates a zeroed `ShmCoverage` region of `byte_len` bytes in `a` (clamped to at least 8 bytes).
export ShmCoverage.New(a: &Arena, byte_len: int): OutOfMemory!ShmCoverage from a {
    actual := if byte_len < 8 { 8 } else { byte_len }
    b := try a.Slice[u8](actual)
    for i in 0..actual {
        b[i] = 0
    }
    return ShmCoverage(buf: b)
}

/// Zeroes the edge count header and all bitmap bytes.
export ShmCoverage.Reset(mut self) {
    for i in 0..self.buf.Len() {
        self.buf[i] = 0
    }
}

/// Returns the total byte capacity of this coverage region.
export ShmCoverage.ByteLen(&self): int {
    return self.buf.Len()
}

/// Maximum number of edge ids addressable in this bitmap.
export ShmCoverage.MaxEdges(&self): u32 {
    if self.buf.Len() <= ShmHeaderBytes {
        return 0
    }
    data_bytes := self.buf.Len() - ShmHeaderBytes
    return Trunc[u32](Cast[u64](data_bytes) *% 8)
}

/// Reads the `u32` active-edge count stored in bytes 0..4.
export ShmCoverage.EdgeCount(&self): u32 {
    return bits.ReadU32LE(self.buf[..], 0) else { 0 }
}

ShmCoverage.WriteCountHeader(mut self, v: u32) {
    if self.buf.Len() < 4 {
        return
    }
    self.buf[0] = Trunc[u8](v & 0xFF)
    self.buf[1] = Trunc[u8]((v >> 8) & 0xFF)
    self.buf[2] = Trunc[u8]((v >> 16) & 0xFF)
    self.buf[3] = Trunc[u8]((v >> 24) & 0xFF)
}

/// Marks edge `id` in the bitmap; returns `true` iff `id` was in range and newly set (not previously marked).
export ShmCoverage.MarkEdge(mut self, id: u32): bool {
    byte_idx := ShmHeaderBytes + Cast[int](id >> 3)
    if byte_idx < ShmHeaderBytes || byte_idx >= self.buf.Len() {
        return false
    }
    mask: u8 = u8(1) << Trunc[u8](id & 7)
    cur := self.buf[byte_idx]
    if (cur & mask) != 0 {
        return false
    }
    self.buf[byte_idx] = cur | mask
    next_count := self.EdgeCount() +% 1
    self.WriteCountHeader(next_count)
    return true
}

/// Returns `true` iff edge `id` is set in the bitmap (G1).
export ShmCoverage.HasEdge(&self, id: u32): bool {
    byte_idx := ShmHeaderBytes + Cast[int](id >> 3)
    if byte_idx < ShmHeaderBytes || byte_idx >= self.buf.Len() {
        return false
    }
    mask: u8 = u8(1) << Trunc[u8](id & 7)
    return (self.buf[byte_idx] & mask) != 0
}

/// Merges edges from `run` into `self` (the cumulative seen bitmap) and returns how many new edges were discovered.
export ShmCoverage.MergeNewEdges(mut self, run: &ShmCoverage): u32 {
    limit := if self.buf.Len() < run.buf.Len() { self.buf.Len() } else { run.buf.Len() }
    if limit <= ShmHeaderBytes {
        return 0
    }
    var newly_found: u32 = 0
    for byte_idx in ShmHeaderBytes..limit {
        src := run.buf[byte_idx]
        if src == 0 {
            continue
        }
        cur := self.buf[byte_idx]
        added := src & ~cur
        if added != 0 {
            self.buf[byte_idx] = cur | added
            for bit in 0..8 {
                if (added & (u8(1) << Trunc[u8](bit))) != 0 {
                    newly_found += 1
                }
            }
        }
    }
    if newly_found > 0 {
        next_count := self.EdgeCount() +% newly_found
        self.WriteCountHeader(next_count)
    }
    return newly_found
}

/// Bounded `FUZZILLI_PRINT` output buffer corresponding to REPRL fd 103.
export view struct FuzzOutBuffer {
    buf: mut []u8
    used: int
    dropped: u64
}

/// Allocates a `FuzzOutBuffer` of `capacity` bytes in `a`.
export FuzzOutBuffer.New(a: &Arena, capacity: int): OutOfMemory!FuzzOutBuffer from a {
    cap := if capacity < 1 { 1 } else { capacity }
    b := try a.Slice[u8](cap)
    return FuzzOutBuffer(buf: b, used: 0, dropped: 0)
}

/// Appends `line` followed by `'\n'` if capacity permits; truncates/counts dropped bytes without panicking (G1).
export FuzzOutBuffer.WriteLine(mut self, line: []u8): bool {
    need := line.Len() + 1
    avail := self.buf.Len() - self.used
    if need > avail {
        self.dropped = self.dropped +% Cast[u64](need)
        return false
    }
    for i in 0..line.Len() {
        self.buf[self.used + i] = line[i]
    }
    self.buf[self.used + line.Len()] = 0x0A
    self.used += need
    return true
}

/// Returns the bytes currently buffered for Fuzzilli output.
export FuzzOutBuffer.Bytes(&self): []u8 from self {
    return self.buf[0..self.used]
}

/// Returns total dropped bytes due to output buffer overflow.
export FuzzOutBuffer.DroppedBytes(&self): u64 {
    return self.dropped
}

/// Resets the output buffer for the next REPRL execution.
export FuzzOutBuffer.Clear(mut self) {
    self.used = 0
    self.dropped = 0
}

/// One retained script entry in the REPRL crash-reproduction ring.
export struct RingScript {
    /// Monotonic execution sequence id.
    export seq: u64
    /// 64-bit FNV-1a hash of the script bytes.
    export hash: u64
    /// Monotonic timestamp (ns) when recorded via `oct_platform.native.MonotonicNowNs`.
    export timestamp_ns: u64
    /// Script payload bytes.
    export bytes: []u8
}

/// Computes a deterministic 64-bit FNV-1a hash over `data` for crash-history logging.
export HashScriptBytes(data: []u8): u64 {
    var h: u64 = 0xCBF2_9CE4_8422_2325
    for b in data {
        h = (h ^ u64(b)) *% 0x0000_0100_0000_01B3
    }
    return h
}

/// Fixed-capacity circular history ring retaining the last `cap` executed scripts since cluster reset.
export view struct ScriptRing {
    slots: List[RingScript]
    cap: int
    head: int
    count: int
    next_seq: u64
}

/// Creates a `ScriptRing` retaining up to `cap` entries (clamped to `[1, ScriptRingCapacity]).
export ScriptRing.New(a: &Arena, cap: int): ScriptRing from a {
    actual := if cap < 1 { 1 } else if cap > ScriptRingCapacity { ScriptRingCapacity } else { cap }
    var slots := List[RingScript].New(a)
    return ScriptRing(slots: slots, cap: actual, head: 0, count: 0, next_seq: 1)
}

/// Records a copy of `script` (allocated in `a`) in the ring, overwriting the oldest entry when full,
/// and returns its sequence id.
export ScriptRing.Push(mut self, a: &Arena into self, script: []u8): OutOfMemory!u64 {
    copy := try a.Slice[u8](script.Len())
    for i in 0..script.Len() {
        copy[i] = script[i]
    }
    seq := self.next_seq
    entry := RingScript(
        seq: seq,
        hash: HashScriptBytes(copy[..]),
        timestamp_ns: native.MonotonicNowNs(),
        bytes: copy[..],
    )
    self.next_seq += 1
    if self.slots.Len() < self.cap {
        try self.slots.Push(entry)
    } else {
        self.slots.ItemsMut()[self.head] = entry
    }
    self.head = (self.head + 1) % self.cap
    if self.count < self.cap {
        self.count += 1
    }
    return seq
}

/// Clears all entries in the ring (e.g. on cluster reset).
export ScriptRing.Clear(mut self) {
    self.slots.Clear()
    self.head = 0
    self.count = 0
}

/// Returns the number of retained scripts in the ring.
export ScriptRing.Len(&self): int {
    return self.count
}

/// Returns the `i`-th oldest retained script (`0 <= i < self.Len`), or `none` if out of range (G1).
export ScriptRing.GetOldest(&self, i: int): ?RingScript from self {
    if i < 0 || i >= self.count {
        return none
    }
    start := if self.count < self.cap { 0 } else { self.head }
    idx := (start + i) % self.cap
    return some(self.slots.Items()[idx])
}
