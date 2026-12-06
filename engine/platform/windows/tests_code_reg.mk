// Why: Verifies Windows dynamic unwind callback registration, argument validation, and `SetValidCallTargets` behavior on executable memory.
// What: Outcome helpers, `TestFixedUnwindLookup`, and six `test` blocks covering callback install/delete, boundary validation, and CFG behavior without `/guard:cf`.
// How: Tests `InstallUnwindCallback`, `DeleteUnwindTable`, and `SetValidCallTargets` against both `std.vm.CodeRegion` views and private `PAGE_EXECUTE_READ` allocations.

import std.raw
import std.vm

// What a registration call returned: RegOk, RegRefused (the wrapper's RegBadArgs), DeleteFailed (an installed
// table the OS would not delete) or the OS's error code.
const RegOk: i64 = -1
const RegRefused: i64 = -2
const DeleteFailed: i64 = -3

const TestRangeBytes: u64 = 131072
const CodeRegionBytes: int = 65536
// The callback word of the tests that install a table: an address in the first 64 KiB, which Windows never maps, so it
// is outside every test range. The OS never calls it, since no thread runs or unwinds code in those ranges, and a call
// would fault at once rather than execute code.
const UncalledCallback: u64 = 4096

type CfgRegister = fn(u64, u64, []u64, bool): RegError!void
type UnwindRegister = fn(u64, u64, u64): RegError!UnwindTable
type UnwindDelete = fn(UnwindTable): bool

// SetValidCallTargets outcome wrapper for tests.
CfgOutcome(register: CfgRegister, base: u64, len: u64, offsets: []u64, valid: bool): i64 {
    return match register(base, len, offsets, valid) {
        ok(_) { RegOk }
        err(RegBadArgs) { RegRefused }
        err(RegOsFailed(code: c)) { c }
    }
}

// InstallUnwindCallback's outcome, a table it installed deleted at once.
InstallOutcome(register: UnwindRegister, remove: UnwindDelete, base: u64, len: u64, callback: u64): i64 {
    return match register(base, len, callback) {
        ok(t) { if remove(t) { RegOk } else { DeleteFailed } }
        err(RegBadArgs) { RegRefused }
        err(RegOsFailed(code: c)) { c }
    }
}

test "windows native unwind callback installs and deletes over a test range" {
    res := VmReserve(TestRangeBytes)
    Assert(res.ok)
    defer Assert(VmRelease(res.addr, TestRangeBytes).ok)

    Assert(InstallOutcome(InstallUnwindCallback, DeleteUnwindTable, res.addr, TestRangeBytes, UncalledCallback) == RegOk)
    // The same range installs again once its table is gone, and two disjoint ranges hold tables at once.
    a := InstallUnwindCallback(res.addr, 65536, UncalledCallback) else {
        Assert(false)
        return
    }
    b := InstallUnwindCallback(res.addr + 65536, 65536, UncalledCallback) else {
        Assert(DeleteUnwindTable(a))
        Assert(false)
        return
    }
    Assert(DeleteUnwindTable(b))
    Assert(DeleteUnwindTable(a))
}

// Runs `body` with the executable base of a sealed 64 KiB std.vm code region, released after it; false if the region
// cannot be made or body fails.
WithCodeRegion(body: fn(u64): bool): bool {
    var passed := false
    unsafe "invariant: the region is released only after body returns, body only registers and unregisters its executable base with the OS and runs nothing in it, so no call target or unwind table outlives it; established by: the bodies below (InstallOutcome deletes its table; SetValidCallTargets fails in this process)" {
        code := vm.CodeRegion.New(CodeRegionBytes) else {
            return false
        }
        passed = body(u64(code.Entry(0)))
        code.Release()
    }
    return passed
}

test "windows native unwind callback installs over a std.vm code region's executable view" {
    Assert(WithCodeRegion(fn(base: u64): bool {
        return InstallOutcome(InstallUnwindCallback, DeleteUnwindTable, base, Cast[u64](CodeRegionBytes), UncalledCallback) == RegOk
    }))
}

test "windows native unwind registration refuses a bad region or callback before any OS call" {
    outcome := fn(base: u64, len: u64, callback: u64): i64 {
        return InstallOutcome(InstallUnwindCallback, DeleteUnwindTable, base, len, callback)
    }
    Assert(outcome(0, 65536, 4096) == RegRefused)
    Assert(outcome(0x1_0000_0010, 65536, 4096) == RegRefused) // not page-aligned
    Assert(outcome(0x1_0000_0000, 0, 4096) == RegRefused)
    Assert(outcome(0x1_0000_0000, 0x1_0000_0000, 4096) == RegRefused)  // past the DWORD length
    Assert(outcome(0xFFFF_FFFF_FFFF_F000, 0x2000, 4096) == RegRefused) // wraps
    Assert(outcome(0x1_0000_0000, 65536, 0) == RegRefused)             // null callback
    // A callback inside the region it would manage, that is, inside generated code, at either end.
    Assert(outcome(0x1_0000_0000, 65536, 0x1_0000_0000) == RegRefused)
    Assert(outcome(0x1_0000_0000, 65536, 0x1_0000_FFFF) == RegRefused)
}

// The edges of InstallUnwindCallback's checks, asserted on the predicate: a live 4 GiB registration with a callback
// word that is no function would be asked for unwind data by any unwind of a pc in that span.
test "windows native unwind registration takes the region's edges exactly" {
    Assert(UnwindArgsOk(0x1_0000_0000, 65536, 0x1_0001_0000))  // the callback one past the region's end
    Assert(UnwindArgsOk(0x1_0000_0000, 65536, 0x0_FFFF_FFFF))  // the callback one below its base
    Assert(UnwindArgsOk(0x1_0000_0000, 0xFFFF_FFFF, 4096))     // the DWORD's largest length
    Assert(!UnwindArgsOk(0x1_0000_0000, 0x1_0000_0000, 4096))  // one more
    Assert(!UnwindArgsOk(0x1_0000_0000, 65536, 0x1_0000_FFF0)) // inside
}

// Whether SetValidCallTargets failed in the OS with a GetLastError code: CfgOutcome is non-negative only for
// RegOsFailed, and above 0 only when GetLastError gave a code.
OsRefused(register: CfgRegister, base: u64, len: u64, offsets: []u64, valid: bool): bool {
    return CfgOutcome(register, base, len, offsets, valid) > 0
}

// Mk links without /guard:cf, so this test process has no CFG and the call does not succeed (per
// Microsoft Docs). The arguments pass the wrapper's checks (a page-aligned executable region, sorted 16-byte aligned offsets
// inside it), so the failure is the OS's own. The exact error code is not asserted because Windows builds may vary
// (ERROR_INVALID_PARAMETER = 87 on Windows 11 x64). Reports whether every call failed.
CfgRefusedWithoutCfg(register: CfgRegister, base: u64): bool {
    len := Cast[u64](CodeRegionBytes)
    offsets: [3]u64 = [0, 16, 65520]
    if !OsRefused(register, base, len, offsets[..], true) {
        return false
    }
    if !OsRefused(register, base, len, offsets[..], false) {
        return false
    }
    // The largest list the wrapper takes reaches the OS too.
    var most: [MaxCallTargets]u64 = [0; MaxCallTargets]
    var i := 0
    for i < MaxCallTargets {
        most[i] = Cast[u64](i) * 1024
        i += 1
    }
    return OsRefused(register, base, len, most[..], true)
}

// Runs `body` with the base of 64 KiB of private PAGE_EXECUTE_READ memory, freed after it; false if the memory cannot
// be had or body fails.
WithPrivateExec(body: fn(u64): bool): bool {
    var p := raw.Null[u8]()
    unsafe "invariant: VirtualAlloc(NULL, 64 KiB, MEM_COMMIT | MEM_RESERVE, PAGE_EXECUTE_READ) dereferences nothing of ours; established by: Win32 kernel32 ABI" {
        p = VirtualAlloc(raw.Null[u8](), Cast[uint](CodeRegionBytes), MemCommit | MemReserve, PageExecuteRead)
    }
    if raw.IsNull(p) {
        return false
    }
    passed := body(u64(raw.Addr(p)))
    var freed: i32 = 0
    unsafe "invariant: p is the base of the live allocation above, freed once after body returns and runs nothing in it; established by: the null check above" {
        freed = VirtualFree(p, 0, MemRelease)
    }
    return passed && freed != 0
}

test "windows native SetValidCallTargets reports the OS's refusal in a process without CFG" {
    // Both kinds of executable memory: a std.vm code region's view, and private memory, where only the missing CFG
    // can explain the refusal.
    body := fn(base: u64): bool {
        return CfgRefusedWithoutCfg(SetValidCallTargets, base)
    }
    Assert(WithCodeRegion(body))
    Assert(WithPrivateExec(body))
}

test "windows native SetValidCallTargets refuses offsets outside the caller's region before any OS call" {
    outcome := fn(base: u64, len: u64, offsets: []u64, valid: bool): i64 {
        return CfgOutcome(SetValidCallTargets, base, len, offsets, valid)
    }
    base: u64 = 0x1_0000_0000
    ok3: [3]u64 = [0, 16, 32]
    Assert(outcome(0, 65536, ok3[..], true) == RegRefused)
    Assert(outcome(base + 8, 65536, ok3[..], true) == RegRefused) // base not page-aligned
    Assert(outcome(base, 65535, ok3[..], true) == RegRefused)     // length not page-aligned
    Assert(outcome(base, 0, ok3[..], true) == RegRefused)
    Assert(outcome(0xFFFF_FFFF_FFFF_F000, 0x2000, ok3[..], true) == RegRefused) // wraps
    none0: [0]u64 = []
    Assert(outcome(base, 65536, none0[..], true) == RegRefused)
    past: [2]u64 = [16, 65536] // the region's end is outside it
    Assert(outcome(base, 65536, past[..], true) == RegRefused)
    far: [1]u64 = [0xFFFF_FFFF_FFFF_FFF0] // an offset that would wrap base + offset
    Assert(outcome(base, 65536, far[..], true) == RegRefused)
    odd: [2]u64 = [0, 8]
    Assert(outcome(base, 65536, odd[..], true) == RegRefused)
    down: [2]u64 = [32, 16]
    Assert(outcome(base, 65536, down[..], true) == RegRefused)
    dup: [2]u64 = [16, 16]
    Assert(outcome(base, 65536, dup[..], true) == RegRefused)
    var many: [MaxCallTargets + 1]u64 = [0; MaxCallTargets + 1]
    var i := 0
    for i <= MaxCallTargets {
        many[i] = Cast[u64](i) * 16
        i += 1
    }
    Assert(outcome(base, 65536, many[..], true) == RegRefused)
}

/// Checks the exact OS row in a live private fixture. Lookup is synchronous and retains no history.
export TestFixedUnwindLookup(pc: u64, base: u64, row: u64): bool {
    var image: uint = 0
    var actual: uint = 0
    unsafe "invariant: RtlLookupFunctionEntry only looks up a PC in the live private fixture, with a live image out pointer and no history; established by: the caller's reservation lifetime and the arguments below" {
        actual = raw.Addr(RtlLookupFunctionEntry(Trunc[uint](pc), raw.OfMut(mut image), raw.Null[u8]()))
    }
    return u64(actual) == row && (row == 0 || u64(image) == base)
}
