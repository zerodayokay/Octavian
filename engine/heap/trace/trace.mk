// Why: fatal engine panics and abnormal exits need a mapped v1 crash-record format storing header metadata and per-agent safepoint ring buffers.
// What: `Layer`, v1 layout constants (`CrashMagic`..`CrashRecordTotalBytes`), `CrashKind`, `TraceEvent`, `AgentSlotState`, `CrashRecordHeader`, and mapped read/write helpers.
// How: reads and writes fixed-offset fields directly into the mapped crash region via `oct_platform.fault` without heap allocation, ignoring unmapped regions safely.

import cx
import oct_platform.fault
import oct_platform.native

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + cx.Layer() + fault.Layer() + native.Layer()
}

/// Magic header word for crash record v1 ("OCTCRSH1" little-endian).
export const CrashMagic: u64 = 0x3148_5352_4354_434F

/// Crash record format version 1.
export const CrashVersion: u32 = 1

/// Maximum UTF-8 byte length stored in the crash-record header file path buffer.
export const CrashMaxFileBytes: int = 256

/// Maximum UTF-8 byte length stored in the crash-record header message buffer.
export const CrashMaxMessageBytes: int = 512

/// Maximum number of per-agent state slots in a v1 crash record.
export const CrashMaxAgentSlots: u32 = 64

/// Number of trace ring entries per agent slot.
export const TraceRingCapacity: u32 = 64

/// Total byte size of the v1 process header (832 bytes, 64-byte aligned).
export const CrashHeaderBytes: u64 = 832

/// Byte size of one TraceEvent entry in a per-agent trace ring.
export const TraceEventBytes: u64 = 16

/// Byte size of one per-agent state slot (48-byte fixed state + 64 * 16-byte ring = 1072 bytes).
export const AgentSlotBytes: u64 = 1072

/// Total byte size of a v1 crash record mapping (header + 64 agent slots = 69,440 bytes).
export const CrashRecordTotalBytes: u64 = 69_440

const OffMagic: u64 = 0
const OffVersion: u64 = 8
const OffKind: u64 = 12
const OffPanicCode: u64 = 16
const OffMaxSlots: u64 = 20
const OffLine: u64 = 24
const OffColumn: u64 = 32
const OffTimestampNs: u64 = 40
const OffFileLen: u64 = 48
const OffMessageLen: u64 = 52
const OffReserved: u64 = 56
const OffFileBuf: u64 = 64
const OffMessageBuf: u64 = 320

const SlotOffRunning: u64 = 0
const SlotOffAgentId: u64 = 4
const SlotOffFuncIndex: u64 = 8
const SlotOffPc: u64 = 12
const SlotOffTier: u64 = 16
const SlotOffLastGcPhase: u64 = 20
const SlotOffLastCompile: u64 = 24
const SlotOffLastExit: u64 = 28
const SlotOffLastPollNs: u64 = 32
const SlotOffRingHead: u64 = 40
const SlotOffRingCount: u64 = 44
const SlotOffRingBase: u64 = 48

/// Termination kind recorded in the v1 crash-record header.
export enum CrashKind {
    /// No abnormal termination recorded yet.
    None
    /// Mk panic recorded via MkPanicHook -> octavian.WriteCrashReport (exit 101).
    Panic
    /// Checking failure recorded via octavian.WriteExit70Report (exit 70).
    Exit70
}

/// One fixed-size trace event stored in a per-agent 64-entry ring buffer.
export struct TraceEvent {
    /// Monotonic nanosecond timestamp when the event was recorded.
    export timestamp_ns: u64
    /// Event kind tag.
    export kind: u32
    /// Event-specific 32-bit detail word.
    export detail: u32
}

/// Per-agent execution and safepoint state stored in a crash-record slot.
export struct AgentSlotState {
    /// True while this agent is actively running on a carrier.
    export running: bool
    /// Agent slot identifier.
    export agent_id: u32
    /// Dense function index at the last safepoint.
    export func_index: u32
    /// Bytecode offset (pc) at the last safepoint.
    export pc: u32
    /// Active execution tier code at the last transition.
    export tier: u32
    /// Last GC phase code observed by this agent.
    export last_gc_phase: u32
    /// Last compiled function index or compile tag.
    export last_compile: u32
    /// Last deopt/exit site or reason code.
    export last_exit: u32
    /// Monotonic nanosecond timestamp of the last safepoint/poll transition.
    export last_poll_ns: u64
}

/// Decoded crash-record v1 process header read back from a mapped file.
export struct CrashRecordHeader {
    /// True iff magic, version, and header layout validated cleanly.
    export valid: bool
    /// Format version (1 for v1).
    export version: u32
    /// Termination kind (None, Panic, or Exit70).
    export kind: CrashKind
    /// Panic code (from runtime.PanicInfo.code, or 70 for Exit70).
    export panic_code: u32
    /// Maximum agent slot count in the record.
    export max_agent_slots: u32
    /// Source line from PanicInfo.
    export line: u64
    /// Source column from PanicInfo.
    export column: u64
    /// Monotonic nanosecond timestamp when the header was written.
    export timestamp_ns: u64
    /// UTF-8 source file path from PanicInfo (empty for Exit70).
    export file: str
    /// UTF-8 panic or failure message.
    export message: str
}

EncodeCrashKind(k: CrashKind): u32 {
    return match k {
        .None { 0 }
        .Panic { 1 }
        .Exit70 { 2 }
    }
}

DecodeCrashKind(v: u32): ?CrashKind {
    return match v {
        0 { some(CrashKind.None) }
        1 { some(CrashKind.Panic) }
        2 { some(CrashKind.Exit70) }
        _ { none }
    }
}

ClampUtf8Len(bs: []u8, max_bytes: int): int {
    if bs.Len() <= max_bytes {
        return bs.Len()
    }
    var n := max_bytes
    for n > 0 && (bs[n] & 0xC0) == 0x80 {
        n -= 1
    }
    return n
}

ReadU32LE(b: []u8, off: int): ?u32 {
    if off < 0 || b.Len() < 4 || off > b.Len() - 4 {
        return none
    }
    v := u32(b[off]) | (u32(b[off + 1]) << 8) | (u32(b[off + 2]) << 16) | (u32(b[off + 3]) << 24)
    return some(v)
}

ReadU64LE(b: []u8, off: int): ?u64 {
    if off < 0 || b.Len() < 8 || off > b.Len() - 8 {
        return none
    }
    var w: u64 = 0
    for i in 0..8 {
        w = w | (u64(b[off + i]) << (Trunc[u64](i) * 8))
    }
    return some(w)
}

/// Initializes the v1 crash-record header and zeroes all agent slots in the active mapping (no-op if unmapped).
export InitCrashRecordHeader() {
    if fault.CrashRecordBase() == 0 {
        return
    }
    _ = fault.ZeroCrashRange(0, CrashRecordTotalBytes)
    _ = fault.WriteCrashU64(OffMagic, CrashMagic)
    _ = fault.WriteCrashU32(OffVersion, CrashVersion)
    _ = fault.WriteCrashU32(OffKind, EncodeCrashKind(CrashKind.None))
    _ = fault.WriteCrashU32(OffPanicCode, 0)
    _ = fault.WriteCrashU32(OffMaxSlots, CrashMaxAgentSlots)
    _ = fault.WriteCrashU64(OffLine, 0)
    _ = fault.WriteCrashU64(OffColumn, 0)
    _ = fault.WriteCrashU64(OffTimestampNs, native.MonotonicNanos())
    _ = fault.WriteCrashU32(OffFileLen, 0)
    _ = fault.WriteCrashU32(OffMessageLen, 0)
    _ = fault.WriteCrashU64(OffReserved, 0)
}

/// Writes the panic header into the active crash-record mapping (allocation-free, lock-free; no-op if unmapped).
export WritePanicHeader(code: u32, file: str, line: int, column: int, message: str) {
    if fault.CrashRecordBase() == 0 {
        return
    }
    _ = fault.WriteCrashU64(OffMagic, CrashMagic)
    _ = fault.WriteCrashU32(OffVersion, CrashVersion)
    _ = fault.WriteCrashU32(OffPanicCode, code)
    _ = fault.WriteCrashU32(OffMaxSlots, CrashMaxAgentSlots)
    safe_line := if line >= 0 { Trunc[u64](line) } else { 0 }
    safe_col := if column >= 0 { Trunc[u64](column) } else { 0 }
    _ = fault.WriteCrashU64(OffLine, safe_line)
    _ = fault.WriteCrashU64(OffColumn, safe_col)
    _ = fault.WriteCrashU64(OffTimestampNs, native.MonotonicNanos())

    _ = fault.ZeroCrashRange(OffFileBuf, Trunc[u64](CrashMaxFileBytes))
    fb := file.AsBytes()
    flen := ClampUtf8Len(fb, CrashMaxFileBytes)
    wrote_f := if flen > 0 { fault.WriteCrashBytes(OffFileBuf, fb[0..flen]) } else { 0 }
    _ = fault.WriteCrashU32(OffFileLen, Trunc[u32](wrote_f))

    _ = fault.ZeroCrashRange(OffMessageBuf, Trunc[u64](CrashMaxMessageBytes))
    mb := message.AsBytes()
    mlen := ClampUtf8Len(mb, CrashMaxMessageBytes)
    wrote_m := if mlen > 0 { fault.WriteCrashBytes(OffMessageBuf, mb[0..mlen]) } else { 0 }
    _ = fault.WriteCrashU32(OffMessageLen, Trunc[u32](wrote_m))

    _ = fault.WriteCrashU32(OffKind, EncodeCrashKind(CrashKind.Panic))
}

/// Writes an Exit70 checking-failure header into the active crash-record mapping (allocation-free; no-op if unmapped).
export WriteExit70Header(message: str) {
    if fault.CrashRecordBase() == 0 {
        return
    }
    _ = fault.WriteCrashU64(OffMagic, CrashMagic)
    _ = fault.WriteCrashU32(OffVersion, CrashVersion)
    _ = fault.WriteCrashU32(OffPanicCode, 70)
    _ = fault.WriteCrashU32(OffMaxSlots, CrashMaxAgentSlots)
    _ = fault.WriteCrashU64(OffLine, 0)
    _ = fault.WriteCrashU64(OffColumn, 0)
    _ = fault.WriteCrashU64(OffTimestampNs, native.MonotonicNanos())

    _ = fault.ZeroCrashRange(OffFileBuf, Trunc[u64](CrashMaxFileBytes))
    _ = fault.WriteCrashU32(OffFileLen, 0)

    _ = fault.ZeroCrashRange(OffMessageBuf, Trunc[u64](CrashMaxMessageBytes))
    mb := message.AsBytes()
    mlen := ClampUtf8Len(mb, CrashMaxMessageBytes)
    wrote_m := if mlen > 0 { fault.WriteCrashBytes(OffMessageBuf, mb[0..mlen]) } else { 0 }
    _ = fault.WriteCrashU32(OffMessageLen, Trunc[u32](wrote_m))

    _ = fault.WriteCrashU32(OffKind, EncodeCrashKind(CrashKind.Exit70))
}

/// Updates per-agent slot `slot` in the active crash-record mapping (no-op if unmapped or slot >= CrashMaxAgentSlots).
export UpdateAgentSlot(slot: u32, st: AgentSlotState) {
    if slot >= CrashMaxAgentSlots || fault.CrashRecordBase() == 0 {
        return
    }
    sb := CrashHeaderBytes +% (u64(slot) *% AgentSlotBytes)
    run_word: u32 = if st.running { 1 } else { 0 }
    _ = fault.WriteCrashU32(sb +% SlotOffRunning, run_word)
    _ = fault.WriteCrashU32(sb +% SlotOffAgentId, st.agent_id)
    _ = fault.WriteCrashU32(sb +% SlotOffFuncIndex, st.func_index)
    _ = fault.WriteCrashU32(sb +% SlotOffPc, st.pc)
    _ = fault.WriteCrashU32(sb +% SlotOffTier, st.tier)
    _ = fault.WriteCrashU32(sb +% SlotOffLastGcPhase, st.last_gc_phase)
    _ = fault.WriteCrashU32(sb +% SlotOffLastCompile, st.last_compile)
    _ = fault.WriteCrashU32(sb +% SlotOffLastExit, st.last_exit)
    _ = fault.WriteCrashU64(sb +% SlotOffLastPollNs, st.last_poll_ns)
}

/// Appends one TraceEvent into per-agent slot `slot`'s 64-entry ring buffer (no-op if unmapped or slot out of range).
export RecordAgentTraceEvent(slot: u32, kind: u32, detail: u32) {
    if slot >= CrashMaxAgentSlots || fault.CrashRecordBase() == 0 {
        return
    }
    sb := CrashHeaderBytes +% (u64(slot) *% AgentSlotBytes)
    head := fault.ReadCrashU32(sb +% SlotOffRingHead) else { 0 }
    cnt := fault.ReadCrashU32(sb +% SlotOffRingCount) else { 0 }
    idx := head % TraceRingCapacity
    eb := sb +% SlotOffRingBase +% (u64(idx) *% TraceEventBytes)
    _ = fault.WriteCrashU64(eb, native.MonotonicNanos())
    _ = fault.WriteCrashU32(eb +% 8, kind)
    _ = fault.WriteCrashU32(eb +% 12, detail)
    next_head := (idx +% 1) % TraceRingCapacity
    next_cnt := if cnt < TraceRingCapacity { cnt +% 1 } else { TraceRingCapacity }
    _ = fault.WriteCrashU32(sb +% SlotOffRingHead, next_head)
    _ = fault.WriteCrashU32(sb +% SlotOffRingCount, next_cnt)
}

InvalidHeader(): CrashRecordHeader {
    return CrashRecordHeader(
        valid: false,
        version: 0,
        kind: CrashKind.None,
        panic_code: 0,
        max_agent_slots: 0,
        line: 0,
        column: 0,
        timestamp_ns: 0,
        file: "",
        message: "",
    )
}

CopyUtf8FromBytes(a: &Arena, src: []u8): OutOfMemory!str from a {
    if src.Len() == 0 {
        return ""
    }
    var buf := try a.Slice[u8](src.Len())
    (mut buf[..]).CopyFrom(src)
    return str.From(buf[..]) else { "" }
}

/// Parses and validates a crash-record v1 header from raw file bytes read by a parent process.
export ReadCrashRecord(a: &Arena, bytes: []u8): OutOfMemory!CrashRecordHeader from a {
    if bytes.Len() < Trunc[int](CrashHeaderBytes) {
        return InvalidHeader()
    }
    magic := ReadU64LE(bytes, Trunc[int](OffMagic)) else { return InvalidHeader() }
    version := ReadU32LE(bytes, Trunc[int](OffVersion)) else { return InvalidHeader() }
    kind_u32 := ReadU32LE(bytes, Trunc[int](OffKind)) else { return InvalidHeader() }
    kind := DecodeCrashKind(kind_u32) else { return InvalidHeader() }
    if magic != CrashMagic || version != CrashVersion {
        return InvalidHeader()
    }
    panic_code := ReadU32LE(bytes, Trunc[int](OffPanicCode)) else { return InvalidHeader() }
    max_slots := ReadU32LE(bytes, Trunc[int](OffMaxSlots)) else { return InvalidHeader() }
    line := ReadU64LE(bytes, Trunc[int](OffLine)) else { return InvalidHeader() }
    column := ReadU64LE(bytes, Trunc[int](OffColumn)) else { return InvalidHeader() }
    ts_ns := ReadU64LE(bytes, Trunc[int](OffTimestampNs)) else { return InvalidHeader() }
    flen_u32 := ReadU32LE(bytes, Trunc[int](OffFileLen)) else { return InvalidHeader() }
    mlen_u32 := ReadU32LE(bytes, Trunc[int](OffMessageLen)) else { return InvalidHeader() }
    if flen_u32 > Trunc[u32](CrashMaxFileBytes) || mlen_u32 > Trunc[u32](CrashMaxMessageBytes) {
        return InvalidHeader()
    }
    flen := Trunc[int](flen_u32)
    mlen := Trunc[int](mlen_u32)
    f_start := Trunc[int](OffFileBuf)
    m_start := Trunc[int](OffMessageBuf)
    file_str := try CopyUtf8FromBytes(a, bytes[f_start..f_start + flen])
    msg_str := try CopyUtf8FromBytes(a, bytes[m_start..m_start + mlen])
    return CrashRecordHeader(
        valid: true,
        version: version,
        kind: kind,
        panic_code: panic_code,
        max_agent_slots: max_slots,
        line: line,
        column: column,
        timestamp_ns: ts_ns,
        file: file_str,
        message: msg_str,
    )
}

/// Decodes per-agent slot `slot` from raw crash-record bytes, or returns none if out of bounds.
export ReadAgentSlot(bytes: []u8, slot: u32): ?AgentSlotState {
    if slot >= CrashMaxAgentSlots {
        return none
    }
    sb_u64 := CrashHeaderBytes +% (u64(slot) *% AgentSlotBytes)
    if sb_u64 +% AgentSlotBytes > Trunc[u64](bytes.Len()) {
        return none
    }
    sb := Trunc[int](sb_u64)
    running_w := ReadU32LE(bytes, sb + Trunc[int](SlotOffRunning)) else { return none }
    agent_id := ReadU32LE(bytes, sb + Trunc[int](SlotOffAgentId)) else { return none }
    func_index := ReadU32LE(bytes, sb + Trunc[int](SlotOffFuncIndex)) else { return none }
    pc := ReadU32LE(bytes, sb + Trunc[int](SlotOffPc)) else { return none }
    tier := ReadU32LE(bytes, sb + Trunc[int](SlotOffTier)) else { return none }
    last_gc := ReadU32LE(bytes, sb + Trunc[int](SlotOffLastGcPhase)) else { return none }
    last_comp := ReadU32LE(bytes, sb + Trunc[int](SlotOffLastCompile)) else { return none }
    last_exit := ReadU32LE(bytes, sb + Trunc[int](SlotOffLastExit)) else { return none }
    last_poll := ReadU64LE(bytes, sb + Trunc[int](SlotOffLastPollNs)) else { return none }
    return some(AgentSlotState(
        running: running_w != 0,
        agent_id: agent_id,
        func_index: func_index,
        pc: pc,
        tier: tier,
        last_gc_phase: last_gc,
        last_compile: last_comp,
        last_exit: last_exit,
        last_poll_ns: last_poll,
    ))
}

/// Reads the chronological trace ring entries (up to 64) for `slot` from raw crash-record bytes.
export ReadAgentTraceEvents(a: &Arena, bytes: []u8, slot: u32): OutOfMemory!List[TraceEvent] from a {
    var out := List[TraceEvent].New(a)
    if slot >= CrashMaxAgentSlots {
        return out
    }
    sb_u64 := CrashHeaderBytes +% (u64(slot) *% AgentSlotBytes)
    if sb_u64 +% AgentSlotBytes > Trunc[u64](bytes.Len()) {
        return out
    }
    sb := Trunc[int](sb_u64)
    head := ReadU32LE(bytes, sb + Trunc[int](SlotOffRingHead)) else { return out }
    cnt := ReadU32LE(bytes, sb + Trunc[int](SlotOffRingCount)) else { return out }
    if cnt == 0 || cnt > TraceRingCapacity || head >= TraceRingCapacity {
        return out
    }
    start := if cnt < TraceRingCapacity { 0 } else { head }
    var i: u32 = 0
    for i < cnt {
        idx := (start +% i) % TraceRingCapacity
        eb := sb + Trunc[int](SlotOffRingBase +% (u64(idx) *% TraceEventBytes))
        ts := ReadU64LE(bytes, eb) else { break }
        k := ReadU32LE(bytes, eb + 8) else { break }
        d := ReadU32LE(bytes, eb + 12) else { break }
        try out.Push(TraceEvent(timestamp_ns: ts, kind: k, detail: d))
        i += 1
    }
    return out
}
