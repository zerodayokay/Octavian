// Why: Verifies unmapped safety, bounded read/write persistence, and concurrent close/reader refcount draining for the crash-record mapping.
// What: `CrashReaderWorker` helper and three `test` blocks covering unmapped no-ops, `OpenCrashRecord`/`CloseCrashRecord` persistence, and concurrent reader teardown.
// How: Runs a background reader worker inside a task scope while closing the crash-record mapping to prove `CloseCrashRecord` drains in-flight accessors without use-after-free.

import oct_base.bits
import std.atomic
import std.fs

struct CrashRaceState {
    ready: atomic.Atomic[u32]
    stop: atomic.Atomic[u32]
    ops: atomic.Atomic[u32]
}

CrashReaderWorker(io: Io, st: &CrashRaceState) {
    // release; pairs with acquire wait in test setup
    _ = st.ready.FetchAdd(1, atomic.Release)
    var spin: u32 = 0
    // acquire; pairs with release in test teardown
    for st.stop.Load(atomic.Acquire) == 0 {
        _ = ReadCrashU64(0)
        _ = WriteCrashU32(8, 0x1234_5678)
        var tmp: [8]u8 = [0; 8]
        _ = ReadCrashBytes(0, mut tmp[..])
        // release; pairs with acquire wait before test teardown
        _ = st.ops.FetchAdd(1, atomic.Release)
        spin = spin +% 1
        if (spin & 15) == 0 {
            _ = io.Yield() else {}
        }
    }
}

test "fault crash record unmapped operations are safe no-ops" {
    Assert(Layer() == 7)
    Assert(CrashRecordBase() == 0)
    Assert(CrashRecordSize() == 0)
    Assert(!WriteCrashU32(0, 1))
    Assert(!WriteCrashU64(0, 2))
    Assert(WriteCrashBytes(0, b"abc") == 0)
    Assert(!ZeroCrashRange(0, 16))
    Assert(ReadCrashU32(0).IsNone())
    Assert(ReadCrashU64(0).IsNone())
    var dst: [8]u8 = [0; 8]
    Assert(ReadCrashBytes(0, mut dst[..]) == 0)
    Assert(!CloseCrashRecord())
}

test "fault OpenCrashRecord bounded read/write and CloseCrashRecord persist to file" (sys: &System) {
    (file: f, path: tmp_path) := fs.CreateTemp(sys.arena, sys.io, "", "oct_fault_") else {
        Assert(false)
        return
    }
    f.Close(sys.io) else {
        f.Abandon()
        Assert(false)
        return
    }
    defer fs.Remove(sys.io, tmp_path) else {}

    Assert(OpenCrashRecord(tmp_path, 4096))
    Assert(CrashRecordBase() != 0)
    Assert(CrashRecordSize() == 4096)

    // Second concurrent open is rejected cleanly.
    Assert(!OpenCrashRecord(tmp_path, 4096))

    Assert(WriteCrashU64(0, 0x1122_3344_5566_7788))
    Assert(WriteCrashU32(8, 0xAABB_CCDD))
    Assert(WriteCrashBytes(12, b"hello") == 5)

    // Out-of-bounds checks fail without touching memory.
    Assert(!WriteCrashU32(4093, 1))
    Assert(!WriteCrashU64(4089, 1))
    Assert(ReadCrashU32(4093).IsNone())
    Assert(ReadCrashU64(4089).IsNone())
    Assert(!ZeroCrashRange(4090, 10))

    Assert(ReadCrashU64(0).Must() == 0x1122_3344_5566_7788)
    Assert(ReadCrashU32(8).Must() == 0xAABB_CCDD)
    var got: [5]u8 = [0; 5]
    Assert(ReadCrashBytes(12, mut got[..]) == 5)
    Assert(got[0] == 104 && got[4] == 111)

    Assert(ZeroCrashRange(12, 5))
    Assert(ReadCrashBytes(12, mut got[..]) == 5)
    Assert(got[0] == 0 && got[4] == 0)

    Assert(CloseCrashRecord())
    Assert(CrashRecordBase() == 0)
    Assert(CrashRecordSize() == 0)

    raw_bytes := fs.ReadBytes(sys.arena, sys.io, tmp_path) else {
        Assert(false)
        return
    }
    Assert(raw_bytes.Len() == 4096)
    Assert(bits.ReadU64LE(raw_bytes, 0).Must() == 0x1122_3344_5566_7788)
    Assert(CrashRecordActiveAccessors() == 0)
}

test "fault CloseCrashRecord drains active-accessor refcount without UAF under concurrent readers" (sys: &System) {
    (file: f, path: tmp_path) := fs.CreateTemp(sys.arena, sys.io, "", "oct_fault_race_") else {
        Assert(false)
        return
    }
    f.Close(sys.io) else {
        f.Abandon()
        Assert(false)
        return
    }
    defer fs.Remove(sys.io, tmp_path) else {}

    var st := CrashRaceState(
        ready: atomic.Atomic[u32].New(0),
        stop: atomic.Atomic[u32].New(0),
        ops: atomic.Atomic[u32].New(0),
    )
    scope sc := sys.io.Scope() {
        sc.go CrashReaderWorker(sys.io, &st)
        sc.go CrashReaderWorker(sys.io, &st)
        // Wait until both reader tasks are scheduled before racing Open/Close.
        // acquire; pairs with release FetchAdd in CrashReaderWorker
        for st.ready.Load(atomic.Acquire) < 2 {
            _ = sys.io.Yield() else {}
        }
        for iter in 0..32 {
            _ = iter
            Assert(OpenCrashRecord(tmp_path, 4096))
            Assert(WriteCrashU64(0, 0xCAFE_BABE_DEAD_BEEF))
            _ = sys.io.Yield() else {}
            Assert(CloseCrashRecord())
            Assert(CrashRecordActiveAccessors() == 0)
            // Duplicate close must return false cleanly.
            Assert(!CloseCrashRecord())
        }
        // Wait until concurrent readers record at least one operation before stopping.
        // acquire; pairs with release FetchAdd in CrashReaderWorker
        for st.ops.Load(atomic.Acquire) == 0 {
            _ = sys.io.Yield() else {}
        }
        // release; pairs with acquire load in CrashReaderWorker
        st.stop.Store(1, atomic.Release)
    }
    Assert(CrashRecordActiveAccessors() == 0)
    // relaxed; scope joined all workers
    Assert(st.ops.Load(atomic.Relaxed) > 0)
}
