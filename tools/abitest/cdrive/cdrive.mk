// Why: Bridges the Mk test runner to the C ABI conformance harness in `tools/abitest/c/abitest.c` across foreign OS threads.
// What: `SetCheckingConfig`, `Run`, `RunPart`, `FailLine`, and the exported C callbacks (`abitest_checking_slot`, `abitest_stress_gc_bits`, `abitest_stress_evacuate_bits`, `abitest_exact_handles`, `abitest_collection_count`, `abitest_heap_lost`, `abitest_run_race`).
// How: Publishes checking/stress configuration via acquire-release atomics and dispatches C entry points through `octavian.RunForeignForTest`.

import octavian
import oct_capi.capi
import std.atomic
import std.build
import std.raw
import std.runtime

/// The C entry of abitest.c: runs every case and returns the number of failed checks.
extern abitest_main(): i32

/// Runs all cases (`part == 0`), core+GC-mode-0 (`part == 1`), or GC-mode-1+extended (`part == 2`).
extern abitest_main_part(part: i32): i32

/// The C concurrent-race worker of abitest.c (`role` 0 or 1) for cross-thread race tests.
extern abitest_race_worker(role: i32): i32

/// Returns the source line of the `idx`-th failed check from the latest `abitest_main` run.
extern abitest_fail_line(idx: i32): i32

var GChecksSlot: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GStressBits: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)
var GStressEvacuateBits: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)

struct ForeignReq {
    mode: i32
    arg: i32
    res: i32
}

/// Configures checking slot and stress bits passed by `oct_tool_abitest.main`.
export SetCheckingConfig(slot: u64, stress_bits: u64, evacuate_bits: u64) {
    // release; pairs with acquire load in abitest_checking_slot.
    GChecksSlot.Store(slot, atomic.Release)
    // release; pairs with acquire load in abitest_stress_gc_bits.
    GStressBits.Store(stress_bits, atomic.Release)
    // release; pairs with acquire load in abitest_stress_evacuate_bits.
    GStressEvacuateBits.Store(evacuate_bits, atomic.Release)
}

/// Exported to abitest.c: returns checking hooks slot (0 when run from cdrive tests without checking hooks).
export extern abitest_checking_slot(): u64 {
    // acquire; pairs with release store in SetCheckingConfig.
    return GChecksSlot.Load(atomic.Acquire)
}

/// Exported to abitest.c: returns `StressGcEveryAlloc | StressVerifyHeap` bitmask.
export extern abitest_stress_gc_bits(): u64 {
    // acquire; pairs with release store in SetCheckingConfig.
    return GStressBits.Load(atomic.Acquire)
}

/// Exported to abitest.c: returns `StressGcEveryAlloc | StressEvacuateAll | StressVerifyHeap` bitmask.
export extern abitest_stress_evacuate_bits(): u64 {
    // acquire; pairs with release store in SetCheckingConfig.
    return GStressEvacuateBits.Load(atomic.Acquire)
}

/// Exported to abitest.c: returns 1 when the runtime uses the exact side-table handle checker (checking hook or non-Release).
export extern abitest_exact_handles(): i32 {
    // acquire; pairs with release store in SetCheckingConfig.
    if GChecksSlot.Load(atomic.Acquire) != 0 || build.Profile != build.ProfileKind.Release {
        return 1
    }
    return 0
}

/// Exported to abitest.c: returns nursery collection count from the most recent entered agent.
export extern abitest_collection_count(): u32 {
    return capi.LastAgentCollectionCount()
}

/// Exported to abitest.c: returns 1 when the most recent entered agent reported heap integrity loss.
export extern abitest_heap_lost(): i32 {
    return if capi.LastAgentHeapLost() { 1 } else { 0 }
}

RunForeignRace(io: Io, req_addr: u64) {
    _ = octavian.RunForeignForTest(io, CallForeignEntry, req_addr)
}

/// Exported to abitest.c: runs `abitest_race_worker(0)` and `abitest_race_worker(1)` simultaneously on two foreign OS threads.
export extern abitest_run_race(): i32 {
    io := runtime.TaskIo() else {
        return 1
    }
    var req0 := ForeignReq(mode: 1, arg: 0, res: 1)
    var req1 := ForeignReq(mode: 2, arg: 0, res: 1)
    a0 := u64(raw.Addr(raw.OfMut(mut req0)))
    a1 := u64(raw.Addr(raw.OfMut(mut req1)))
    scope s := io.Scope() {
        s.go RunForeignRace(io, a0)
        s.go RunForeignRace(io, a1)
    }
    return req0.res + req1.res
}

CallForeignEntry(req_addr: u64) {
    // Runs on a real foreign OS thread (FromCNeeded -> RunFromC) matching real embedders.
    unsafe "invariant: req_addr points to a live ForeignReq on Run()/RunPart()/abitest_run_race()/FailLine()'s stack while RunForeignForTest joins before returning; mode 0 runs abitest_main, 1..2 run abitest_race_worker, 3 reads abitest_fail_line, and 4 runs abitest_main_part; established by: tools/abitest/c/abitest.c and JoinEngineThread" {
        rp := raw.FromAddr[ForeignReq](Trunc[uint](req_addr))
        mode := (*rp).mode
        (*rp).res = if mode == 0 {
            abitest_main()
        } else if mode == 3 {
            abitest_fail_line((*rp).arg)
        } else if mode == 4 {
            abitest_main_part((*rp).arg)
        } else {
            abitest_race_worker(mode - 1)
        }
    }
}

/// Runs the C ABI conformance program in process on a foreign OS thread and returns its number of failed checks.
export Run(): i32 {
    io := runtime.TaskIo() else {
        return -1
    }
    var req := ForeignReq(mode: 0, arg: 0, res: -1)
    if !octavian.RunForeignForTest(io, CallForeignEntry, u64(raw.Addr(raw.OfMut(mut req)))) {
        return -1
    }
    return req.res
}

/// Runs a partition (`0` = all, `1` = core + GC stress mode 0, `2` = GC evacuate mode 1 + full C ABI surface) on a foreign OS thread.
export RunPart(part: i32): i32 {
    io := runtime.TaskIo() else {
        return -1
    }
    var req := ForeignReq(mode: 4, arg: part, res: -1)
    if !octavian.RunForeignForTest(io, CallForeignEntry, u64(raw.Addr(raw.OfMut(mut req)))) {
        return -1
    }
    return req.res
}

/// Returns the line number of the `idx`-th failed check from the last `Run()` call.
export FailLine(idx: i32): i32 {
    io := runtime.TaskIo() else {
        return 0
    }
    var req := ForeignReq(mode: 3, arg: idx, res: 0)
    if !octavian.RunForeignForTest(io, CallForeignEntry, u64(raw.Addr(raw.OfMut(mut req)))) {
        return 0
    }
    return req.res
}
