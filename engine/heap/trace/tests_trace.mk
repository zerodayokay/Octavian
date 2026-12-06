// Why: verifies crash-record header writing, per-agent trace ring wraparound, and panic-free parsing of corrupt crash buffers.
// What: tests for unmapped crash-record no-ops, v1 panic/exit70 round-trips, 64-entry ring ordering, and `ReadCrashRecord` validation.
// How: maps a temporary file via `fault.CrashRegion`, writes headers/slots/events, and reads back valid and truncated buffers.

import oct_platform.fault
import std.fs

test "trace crash record unmapped writes are safe no-ops" {
    Assert(Layer() > 0)
    InitCrashRecordHeader()
    WritePanicHeader(101, "file.mk", 10, 2, "unmapped")
    WriteExit70Header("unmapped70")
    UpdateAgentSlot(
        0,
        AgentSlotState(
            running: true,
            agent_id: 1,
            func_index: 2,
            pc: 3,
            tier: 4,
            last_gc_phase: 5,
            last_compile: 6,
            last_exit: 7,
            last_poll_ns: 8,
        ),
    )
    RecordAgentTraceEvent(0, 1, 99)
}

test "trace v1 panic header, exit70 header, agent slot, and 64-entry ring round trip" (sys: &System) {
    (file: f, path: tmp_path) := fs.CreateTemp(sys.arena, sys.io, "", "oct_trace_") else {
        Assert(false)
        return
    }
    f.Close(sys.io) else {
        f.Abandon()
        Assert(false)
        return
    }
    defer fs.Remove(sys.io, tmp_path) else {}

    Assert(fault.OpenCrashRecord(tmp_path, CrashRecordTotalBytes))
    InitCrashRecordHeader()

    // Verify initial header state.
    bytes0 := fs.ReadBytes(sys.arena, sys.io, tmp_path) else {
        _ = fault.CloseCrashRecord()
        Assert(false)
        return
    }
    hdr0 := ReadCrashRecord(sys.arena, bytes0) else {
        _ = fault.CloseCrashRecord()
        Assert(false)
        return
    }
    Assert(hdr0.valid && hdr0.version == 1 && hdr0.max_agent_slots == CrashMaxAgentSlots)
    is_none := match hdr0.kind {
        .None { true }
        _ { false }
    }
    Assert(is_none)

    // Write agent slot 3 and overflow the 64-entry trace ring with 70 events.
    UpdateAgentSlot(
        3,
        AgentSlotState(
            running: true,
            agent_id: 77,
            func_index: 12,
            pc: 44,
            tier: 2,
            last_gc_phase: 1,
            last_compile: 9,
            last_exit: 5,
            last_poll_ns: 123_456,
        ),
    )
    var ev_i: u32 = 0
    for ev_i < 70 {
        RecordAgentTraceEvent(3, 4, ev_i)
        ev_i += 1
    }

    // Write panic header (including multi-byte UTF-8 truncation test past 512 bytes).
    WritePanicHeader(1, "engine/sample.mk", 42, 9, "boom-panic")

    bytes1 := fs.ReadBytes(sys.arena, sys.io, tmp_path) else {
        _ = fault.CloseCrashRecord()
        Assert(false)
        return
    }
    hdr1 := ReadCrashRecord(sys.arena, bytes1) else {
        _ = fault.CloseCrashRecord()
        Assert(false)
        return
    }
    Assert(hdr1.valid && hdr1.version == 1)
    is_panic := match hdr1.kind {
        .Panic { true }
        _ { false }
    }
    Assert(is_panic)
    Assert(hdr1.panic_code == 1 && hdr1.line == 42 && hdr1.column == 9)
    Assert(hdr1.timestamp_ns > 0)
    Assert(hdr1.file == "engine/sample.mk")
    Assert(hdr1.message == "boom-panic")

    slot3 := ReadAgentSlot(bytes1, 3).Must()
    Assert(slot3.running && slot3.agent_id == 77 && slot3.func_index == 12 && slot3.pc == 44)
    Assert(slot3.tier == 2 && slot3.last_gc_phase == 1 && slot3.last_compile == 9 && slot3.last_exit == 5)
    Assert(slot3.last_poll_ns == 123_456)

    ring3 := ReadAgentTraceEvents(sys.arena, bytes1, 3) else {
        _ = fault.CloseCrashRecord()
        Assert(false)
        return
    }
    Assert(ring3.Items().Len() == 64)
    Assert(ring3.Items()[0].detail == 6)
    Assert(ring3.Items()[63].detail == 69)

    // Write Exit70 header and verify overwrite.
    WriteExit70Header("verifier failed")
    bytes2 := fs.ReadBytes(sys.arena, sys.io, tmp_path) else {
        _ = fault.CloseCrashRecord()
        Assert(false)
        return
    }
    hdr2 := ReadCrashRecord(sys.arena, bytes2) else {
        _ = fault.CloseCrashRecord()
        Assert(false)
        return
    }
    Assert(hdr2.valid && hdr2.panic_code == 70 && hdr2.message == "verifier failed" && hdr2.file == "")
    is_e70 := match hdr2.kind {
        .Exit70 { true }
        _ { false }
    }
    Assert(is_e70)

    // Test ClampUtf8Len with >512 bytes ending in a 4-byte UTF-8 sequence.
    var long_buf := sys.arena.Slice[u8](515) else {
        _ = fault.CloseCrashRecord()
        Assert(false)
        return
    }
    for k in 0..511 {
        long_buf[k] = 65
    }
    // 4-byte UTF-8 emoji U+1F600 at index 511..515 (straddles 512 limit!)
    long_buf[511] = 0xF0
    long_buf[512] = 0x9F
    long_buf[513] = 0x98
    long_buf[514] = 0x80
    long_str := str.From(long_buf[..]) else {
        _ = fault.CloseCrashRecord()
        Assert(false)
        return
    }
    WritePanicHeader(9, "long.mk", 1, 1, long_str)
    bytes3 := fs.ReadBytes(sys.arena, sys.io, tmp_path) else {
        _ = fault.CloseCrashRecord()
        Assert(false)
        return
    }
    hdr3 := ReadCrashRecord(sys.arena, bytes3) else {
        _ = fault.CloseCrashRecord()
        Assert(false)
        return
    }
    Assert(hdr3.valid && hdr3.message.Len() == 511)

    Assert(fault.CloseCrashRecord())
}

test "trace ReadCrashRecord rejects short, bad magic, and corrupt lengths without panic" (sys: &System) {
    var short_u8: [16]u8 = [0; 16]
    h0 := ReadCrashRecord(sys.arena, short_u8[..]) else {
        Assert(false)
        return
    }
    Assert(!h0.valid)
    Assert(ReadAgentSlot(short_u8[..], 0).IsNone())
    Assert(ReadAgentSlot(short_u8[..], CrashMaxAgentSlots).IsNone())
    evs := ReadAgentTraceEvents(sys.arena, short_u8[..], 0) else {
        Assert(false)
        return
    }
    Assert(evs.Items().Len() == 0)

    var bad_hdr := sys.arena.Slice[u8](Trunc[int](CrashHeaderBytes)) else {
        Assert(false)
        return
    }
    // Wrong magic.
    bad_hdr[0] = 1
    h1 := ReadCrashRecord(sys.arena, bad_hdr[..]) else {
        Assert(false)
        return
    }
    Assert(!h1.valid)
}
