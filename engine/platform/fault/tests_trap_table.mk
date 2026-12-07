import std.atomic
import stdvm = std.vm
import vm

// Emits machine code into a freshly created `std.vm.CodeRegion` at offset 0 and flushes icache.
TrapTestPutCode(r: mut stdvm.CodeRegion, code: []u8): bool {
    unsafe "invariant: code.Len() fits inside r's 4096-byte code region; established by: caller passes <= 32-byte test snippet" {
        var w := r.Edit() else {
            return false
        }
        defer w.Done()
        var dst := w.Bytes()
        for i in 0..code.Len() {
            dst[i] = code[i]
        }
        w.Flush(0, code.Len())
        return true
    }
}

// Calls a tiny x86-64 test snippet at `entry` with `arg` in `rcx`, returning `eax`.
TrapTestCallX64(entry: uint, arg: uint): u32 {
    var out: u32 = 0
    if Target.arch == Arch.X64 {
        unsafe "invariant: entry points to a validated test snippet in a live CodeRegion that touches only [rcx] or executes ud2 and returns cleanly via ret; established by: TrapTestPutCode and RegisterTrapSites above" {
            asm("sub rsp, 128\ncall {fn_addr}\nadd rsp, 128", fn_addr: in(reg) entry, in("rcx") arg, out("eax") out, clobber_abi("C"))
        }
    }
    return out
}

struct TrapLockHoldState {
    held: atomic.Atomic[u32]
    done: atomic.Atomic[u32]
}

TrapHoldClaimLock(io: Io, st: &TrapLockHoldState) {
    var g := ClaimLock.Lock()
    // release; pairs with acquire wait in live fault test
    st.held.Store(1, atomic.Release)
    // acquire; pairs with release store in live fault test
    for st.done.Load(atomic.Acquire) == 0 {
        _ = io.Yield() else {}
        atomic.Pause()
    }
    g.Unlock()
}

struct TrapRaceState {
    stop: atomic.Atomic[u32]
    bad: atomic.Atomic[u32]
    lookups: atomic.Atomic[u32]
    writes: atomic.Atomic[u32]
}

TrapRaceReader(io: Io, st: &TrapRaceState, anchor_pc: u64, anchor_handler: u64) {
    var iter: u32 = 0
    // acquire; pairs with release store in test teardown
    for st.stop.Load(atomic.Acquire) == 0 {
        hit := LookupTrapSite(anchor_pc) else {
            // relaxed; failure flag read after scope join
            _ = st.bad.FetchAdd(1, atomic.Relaxed)
            return
        }
        if hit.fault_pc != anchor_pc || hit.handler_pc != anchor_handler || hit.kind != u8(TrapKind.OutOfBounds) {
            // relaxed; failure flag read after scope join
            _ = st.bad.FetchAdd(1, atomic.Relaxed)
            return
        }
        // Probe a transient address to exercise binary search across live swaps.
        if t := LookupTrapSite(0x4000_0020) {
            if t.fault_pc != 0x4000_0020 || t.handler_pc != 0x4000_9020 || t.kind != u8(TrapKind.Unreachable) {
                // relaxed; failure flag read after scope join
                _ = st.bad.FetchAdd(1, atomic.Relaxed)
                return
            }
        }
        // relaxed; counter read after scope join
        _ = st.lookups.FetchAdd(1, atomic.Relaxed)
        iter = iter +% 1
        if (iter & 31) == 0 {
            _ = io.Yield() else {}
        }
    }
}

TrapRaceWriter(io: Io, st: &TrapRaceState, base_pc: u64) {
    for round in 0..40 {
        _ = round
        batch := [
            TrapSite(fault_pc: base_pc +% 0x40, handler_pc: base_pc +% 0x9040, kind: u8(TrapKind.TableOutOfBounds)),
            TrapSite(fault_pc: base_pc +% 0x10, handler_pc: base_pc +% 0x9010, kind: u8(TrapKind.OutOfBounds)),
            TrapSite(fault_pc: base_pc +% 0x20, handler_pc: base_pc +% 0x9020, kind: u8(TrapKind.Unreachable)),
            TrapSite(fault_pc: base_pc +% 0x30, handler_pc: base_pc +% 0x9030, kind: u8(TrapKind.IntDivByZero)),
        ]
        if !RegisterTrapSites(batch[..]) {
            // relaxed; failure flag read after scope join
            _ = st.bad.FetchAdd(1, atomic.Relaxed)
            return
        }
        if UnregisterTrapRange(base_pc, base_pc +% 0x100) != 4 {
            // relaxed; failure flag read after scope join
            _ = st.bad.FetchAdd(1, atomic.Relaxed)
            return
        }
        // relaxed; counter read after scope join
        _ = st.writes.FetchAdd(1, atomic.Relaxed)
        _ = io.Yield() else {}
    }
}

test "trap table: register unsorted/sorted batches, binary search, duplicate and invalid rejection" {
    ClearTrapSites()
    defer ClearTrapSites()

    Assert(TrapSiteCount() == 0)
    Assert(LookupTrapSite(0).IsNone())
    Assert(LookupTrapSite(0x1000).IsNone())

    // Empty batch is a clean no-op.
    empty: [0]TrapSite = []
    Assert(RegisterTrapSites(empty[..]))
    Assert(TrapSiteCount() == 0)

    // Invalid entries (zero fault_pc, zero handler_pc, TrapKind.None) are rejected atomically.
    Assert(!RegisterTrapSites([TrapSite(fault_pc: 0, handler_pc: 0x2000, kind: u8(TrapKind.OutOfBounds))][..]))
    Assert(!RegisterTrapSites([TrapSite(fault_pc: 0x1000, handler_pc: 0, kind: u8(TrapKind.OutOfBounds))][..]))
    Assert(!RegisterTrapSites([TrapSite(fault_pc: 0x1000, handler_pc: 0x2000, kind: u8(TrapKind.None))][..]))
    Assert(TrapSiteCount() == 0)

    // Unsorted batch exercises in-place heapsort and stores all 9 TrapKind variants accurately.
    unsorted := [
        TrapSite(fault_pc: 0x5000, handler_pc: 0x5F00, kind: u8(TrapKind.InvalidConversion)),
        TrapSite(fault_pc: 0x2000, handler_pc: 0x2F00, kind: u8(TrapKind.Unreachable)),
        TrapSite(fault_pc: 0x9000, handler_pc: 0x9F00, kind: u8(TrapKind.TableOutOfBounds)),
        TrapSite(fault_pc: 0x1000, handler_pc: 0x1F00, kind: u8(TrapKind.OutOfBounds)),
        TrapSite(fault_pc: 0x8000, handler_pc: 0x8F00, kind: u8(TrapKind.StackOverflow)),
        TrapSite(fault_pc: 0x3000, handler_pc: 0x3F00, kind: u8(TrapKind.IntDivByZero)),
        TrapSite(fault_pc: 0x7000, handler_pc: 0x7F00, kind: u8(TrapKind.IndirectCallNull)),
        TrapSite(fault_pc: 0x4000, handler_pc: 0x4F00, kind: u8(TrapKind.IntOverflow)),
        TrapSite(fault_pc: 0x6000, handler_pc: 0x6F00, kind: u8(TrapKind.IndirectCallTypeMismatch)),
    ]
    Assert(RegisterTrapSites(unsorted[..]))
    Assert(TrapSiteCount() == 9)

    for s in unsorted {
        got := LookupTrapSite(s.fault_pc).Must()
        Assert(got.fault_pc == s.fault_pc && got.handler_pc == s.handler_pc && got.kind == s.kind)
        Assert(LookupTrapSite(s.fault_pc -% 1).IsNone())
        Assert(LookupTrapSite(s.fault_pc +% 1).IsNone())
    }

    // Internal duplicate in incoming batch fails atomically without modifying the active bank.
    dup_internal := [
        TrapSite(fault_pc: 0xA000, handler_pc: 0xAF00, kind: u8(TrapKind.OutOfBounds)),
        TrapSite(fault_pc: 0xA000, handler_pc: 0xAF01, kind: u8(TrapKind.Unreachable)),
    ]
    Assert(!RegisterTrapSites(dup_internal[..]))
    Assert(TrapSiteCount() == 9)
    Assert(LookupTrapSite(0xA000).IsNone())

    // Duplicate against an existing site fails atomically without adding the non-duplicate sibling.
    dup_existing := [
        TrapSite(fault_pc: 0x0500, handler_pc: 0x0F00, kind: u8(TrapKind.OutOfBounds)),
        TrapSite(fault_pc: 0x3000, handler_pc: 0x3FFF, kind: u8(TrapKind.OutOfBounds)),
    ]
    Assert(!RegisterTrapSites(dup_existing[..]))
    Assert(TrapSiteCount() == 9)
    Assert(LookupTrapSite(0x0500).IsNone())
    Assert(LookupTrapSite(0x3000).Must().handler_pc == 0x3F00)

    // Interleaved sorted batch merges cleanly across double-buffer swap.
    interleaved := [
        TrapSite(fault_pc: 0x0500, handler_pc: 0x0F00, kind: u8(TrapKind.OutOfBounds)),
        TrapSite(fault_pc: 0x3500, handler_pc: 0x3F50, kind: u8(TrapKind.Unreachable)),
        TrapSite(fault_pc: 0xA500, handler_pc: 0xAF50, kind: u8(TrapKind.TableOutOfBounds)),
    ]
    Assert(RegisterTrapSites(interleaved[..]))
    Assert(TrapSiteCount() == 12)
    Assert(LookupTrapSite(0x0500).Must().handler_pc == 0x0F00)
    Assert(LookupTrapSite(0x3500).Must().handler_pc == 0x3F50)
    Assert(LookupTrapSite(0xA500).Must().handler_pc == 0xAF50)

    // UnregisterTrapRange uses half-open [start_pc, end_pc).
    Assert(UnregisterTrapRange(0x4000, 0x4000) == 0)
    Assert(UnregisterTrapRange(0x5000, 0x4000) == 0)
    Assert(UnregisterTrapRange(0xB000, 0xC000) == 0)
    Assert(UnregisterTrapRange(0x2000, 0x5000) == 4) // 0x2000, 0x3000, 0x3500, 0x4000; keeps 0x5000
    Assert(TrapSiteCount() == 8)
    Assert(LookupTrapSite(0x2000).IsNone())
    Assert(LookupTrapSite(0x3500).IsNone())
    Assert(LookupTrapSite(0x4000).IsNone())
    Assert(LookupTrapSite(0x5000).Must().handler_pc == 0x5F00)
    Assert(LookupTrapSite(0x1000).Must().handler_pc == 0x1F00)

    ClearTrapSites()
    Assert(TrapSiteCount() == 0)
    Assert(LookupTrapSite(0x1000).IsNone())
    Assert(LookupTrapSite(0x5000).IsNone())
}

test "trap table: exact TrapTableCap fill, overflow refusal, and slot reuse after unregister" {
    ClearTrapSites()
    defer ClearTrapSites()

    var batch: [256]TrapSite = [TrapSite(fault_pc: 0, handler_pc: 0, kind: 0); 256]
    var base: u64 = 0x10_0000
    chunks := TrapTableCap / 256
    for c in 0..chunks {
        for i in 0..256 {
            idx := c * 256 + i
            pc := base +% Cast[u64](idx) *% 8
            batch[i] = TrapSite(fault_pc: pc, handler_pc: pc +% 4, kind: u8(TrapKind.OutOfBounds))
        }
        Assert(RegisterTrapSites(batch[..]))
    }
    Assert(Cast[int](TrapSiteCount()) == TrapTableCap)

    // One more entry overflows capacity and leaves the full table intact.
    extra := [TrapSite(fault_pc: 0x9000_0000, handler_pc: 0x9000_0004, kind: u8(TrapKind.Unreachable))]
    Assert(!RegisterTrapSites(extra[..]))
    Assert(Cast[int](TrapSiteCount()) == TrapTableCap)
    Assert(LookupTrapSite(base).Must().handler_pc == base +% 4)
    last_pc := base +% Cast[u64](TrapTableCap - 1) *% 8
    Assert(LookupTrapSite(last_pc).Must().handler_pc == last_pc +% 4)

    // Removing one site frees room for the extra site.
    Assert(UnregisterTrapRange(base, base +% 8) == 1)
    Assert(Cast[int](TrapSiteCount()) == TrapTableCap - 1)
    Assert(RegisterTrapSites(extra[..]))
    Assert(Cast[int](TrapSiteCount()) == TrapTableCap)
    Assert(LookupTrapSite(0x9000_0000).Must().kind == u8(TrapKind.Unreachable))
}

test "trap table: concurrent writers and readers never tear or lose entries" (sys: &System) {
    ClearTrapSites()
    defer ClearTrapSites()

    anchor_pc: u64 = 0x2000_0008
    anchor_handler: u64 = 0x2000_9008
    Assert(RegisterTrapSites([TrapSite(fault_pc: anchor_pc, handler_pc: anchor_handler, kind: u8(TrapKind.OutOfBounds))][..]))

    var st := TrapRaceState(
        stop: atomic.Atomic[u32].New(0),
        bad: atomic.Atomic[u32].New(0),
        lookups: atomic.Atomic[u32].New(0),
        writes: atomic.Atomic[u32].New(0),
    )
    scope sc := sys.io.Scope() {
        sc.go TrapRaceReader(sys.io, &st, anchor_pc, anchor_handler)
        sc.go TrapRaceReader(sys.io, &st, anchor_pc, anchor_handler)
        sc.go TrapRaceWriter(sys.io, &st, 0x4000_0000)
        sc.go TrapRaceWriter(sys.io, &st, 0x5000_0000)
        // Wait for both writers (80 total register/unregister cycles) and active lookups.
        // relaxed; polling progress counters from sibling tasks
        for st.writes.Load(atomic.Relaxed) < 80 || st.lookups.Load(atomic.Relaxed) < 64 {
            _ = sys.io.Yield() else {}
        }
        // release; pairs with acquire load in TrapRaceReader
        st.stop.Store(1, atomic.Release)
    }
    // relaxed; scope joined all tasks
    Assert(st.bad.Load(atomic.Relaxed) == 0)
    // relaxed; scope joined all tasks
    Assert(st.lookups.Load(atomic.Relaxed) >= 64)
    Assert(TrapSiteCount() == 1)
    Assert(LookupTrapSite(anchor_pc).Must().handler_pc == anchor_handler)
}

test "trap table: live hardware Access and Illegal faults redirect via Filter and never deadlock on ClaimLock" (sys: &System) {
    if Target.arch != Arch.X64 {
        return
    }
    ClearTrapSites()
    defer ClearTrapSites()
    InstallFilter()
    defer {
        _ = ReleaseFilter()
    }

    // Reserve an uncommitted PAGE_NOACCESS region to trigger a deterministic Access fault.
    guard := vm.Reservation.ReserveRegion(65536).Must()
    defer guard.Release()

    // CodeRegion with two snippets:
    //   [0..8):  8B 01 (mov eax, [rcx]) | B8 99 00 00 00 (mov eax, 0x99) | C3 (ret at +7)
    //   [16..24): 0F 0B (ud2)           | B8 88 00 00 00 (mov eax, 0x88) | C3 (ret at +23)
    snippet: [24]u8 = [
        0x8B, 0x01, 0xB8, 0x99, 0x00, 0x00, 0x00, 0xC3,
        0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90,
        0x0F, 0x0B, 0xB8, 0x88, 0x00, 0x00, 0x00, 0xC3,
    ]
    unsafe "invariant: 4096-byte executable CodeRegion is released via defer before returning, and offsets 0 and 16 lie inside it; established by: std.vm.CodeRegion.New(4096)" {
        var region := stdvm.CodeRegion.New(4096) else {
            Assert(false)
            return
        }
        defer region.Release()
        Assert(TrapTestPutCode(mut region, snippet[..]))

        access_entry := region.Entry(0)
        illegal_entry := region.Entry(16)

        sites := [
            TrapSite(fault_pc: u64(access_entry), handler_pc: u64(access_entry) +% 7, kind: u8(TrapKind.OutOfBounds)),
            TrapSite(fault_pc: u64(illegal_entry), handler_pc: u64(illegal_entry) +% 7, kind: u8(TrapKind.Unreachable)),
        ]
        Assert(RegisterTrapSites(sites[..]))

        // 1. Unclaimed guard-page Access fault redirects to ret with rax = TrapKind.OutOfBounds (1).
        got_oob := TrapTestCallX64(access_entry, Trunc[uint](guard.Base() +% 16))
        Assert(got_oob == u32(TrapKind.OutOfBounds))

        // 2. Illegal instruction (ud2) redirects to ret with rax = TrapKind.Unreachable (2).
        got_unreach := TrapTestCallX64(illegal_entry, 0)
        Assert(got_unreach == u32(TrapKind.Unreachable))

        // 3. Even when the faulting address lies inside a Claim()-ed range, trap-site redirect takes precedence over exit 71.
        Assert(Claim(guard.Base(), 65536, ClaimKind.CageData, 77, NoAgent))
        defer {
            _ = Unclaim(guard.Base())
        }
        got_claimed_oob := TrapTestCallX64(access_entry, Trunc[uint](guard.Base() +% 32))
        Assert(got_claimed_oob == u32(TrapKind.OutOfBounds))

        // 4. Live hardware fault while another task holds ClaimLock completes lock-free without deadlock.
        var hold := TrapLockHoldState(held: atomic.Atomic[u32].New(0), done: atomic.Atomic[u32].New(0))
        scope sc := sys.io.Scope() {
            sc.go TrapHoldClaimLock(sys.io, &hold)
            // acquire; pairs with release store in TrapHoldClaimLock
            for hold.held.Load(atomic.Acquire) == 0 {
                _ = sys.io.Yield() else {}
            }
            got_locked := TrapTestCallX64(access_entry, Trunc[uint](guard.Base() +% 48))
            Assert(got_locked == u32(TrapKind.OutOfBounds))
            // release; pairs with acquire load in TrapHoldClaimLock
            hold.done.Store(1, atomic.Release)
        }
    }
}
