// Why: Verifies claim-table lookup, fault-sink isolation, diagnostic formatting, dependency hygiene, and live fault-filter exit behavior.
// What: Ten `test` blocks and child-process fault triggers covering claim bounds, table isolation, status-71 termination, stack-overflow passthrough, writer-lock contention, and JIT code-map attribution.
// How: Re-executes the test binary in child processes for fatal fault cases and checks exit statuses and standard-error diagnostics from the parent.

import std.atomic
import std.fs
import std.proc
import std.raw
import std.runtime
import vm

const OwnerCluster: u32 = 0xBEEF
const OwnerAgent: u32 = 7
const RegionBytes: u64 = 65536
const ClaimedLine: str = "octavian: fault at a claimed address, exit 71: addr="

Contains(hay: []u8, needle: str): bool {
    s := str.From(hay) else {
        return false
    }
    return s.Find(needle).IsSome()
}

// The 16 hex digits after "addr=0x" in the diagnostic, or none.
DiagAddr(text: []u8): ?u64 {
    s := str.From(text) else {
        return none
    }
    at := s.Find("addr=0x") else {
        return none
    }
    b := text[at + 7..]
    if b.Len() < 16 {
        return none
    }
    var v: u64 = 0
    for i in 0..16 {
        c := b[i]
        d := if c >= 48 && c <= 57 { c - 48 } else if c >= 97 && c <= 102 { c - 87 } else { 255 }
        if d == 255 {
            return none
        }
        v = (v << 4) | u64(d)
    }
    return some(v)
}

// Recurses until the task's stack overflows; `pad` keeps each frame large and live.
Overflow(n: u64): u64 {
    var pad: [64]u64 = [n; 64]
    return Overflow(n +% 1) +% pad[Trunc[int](n & 63)]
}

// An address in the guard page at the bottom of the running task's slot: StackBounds' lo is the slot's base plus its
// guard page plus, on Windows, the 16 KiB a fault handler is guaranteed (std/runtime/runtime.mk,
// std/task/runtime.mk, std/task/spawn.mk). A read there is Mk's `Stack` fault.
GuardPageAddr(): u64 {
    b := runtime.StackBounds()
    guarantee: u64 = if Target.os == Os.Windows { 16384 } else { 0 }
    return u64(b.lo) -% guarantee -% 4096 +% 8
}

// A task that holds the claim table's writer lock until the parent's fault ends the process.
HoldClaimLock(io: Io, held: &atomic.Atomic[u32]) {
    var g := ClaimLock.Lock()
    // release; pairs with the faulting task's acquire load
    held.Store(1, atomic.Release)
    for {
        io.Yield() else {}
        atomic.Pause()
        if held.Load(atomic.Acquire) == 2 {
            break
        }
    }
    g.Unlock()
}

// The child's side: reserves a 64 KiB region, claims it unless `claim` is false, adds the filter, and reads it.
FaultChild(sys: &System, claim: bool, hold_lock: bool) {
    InstallFilter()
    r := vm.Reservation.ReserveRegion(RegionBytes) else {
        proc.Exit(3)
    }
    if claim && !Claim(r.Base(), RegionBytes, ClaimKind.CageObject, OwnerCluster, OwnerAgent) {
        proc.Exit(4)
    }
    sys.Print("expect {a}\n", (a: r.Base() +% 8)) else {}
    // TerminateProcess runs no exit routine, so the line is flushed before the fault.
    var w := sys.Stdout()
    w.Flush() else {}
    var held := atomic.Atomic[u32].New(0)
    scope sc := sys.io.Scope() {
        if hold_lock {
            sc.go HoldClaimLock(sys.io, &held)
            // acquire; pairs with HoldClaimLock's release store
            for held.Load(atomic.Acquire) == 0 {
                sys.io.Yield() else {}
            }
        }
        // A deliberate fault: the next statement must not run.
        var v: u64 = 0
        unsafe "invariant: r is a live reservation of RegionBytes > 16 bytes, reserved and never committed, so the read at its base + 8 faults and this child process ends there; established by: ReserveRegion above" {
            v = raw.Read[u64](raw.FromAddr[u64](Trunc[uint](r.Base() +% 8)))
        }
        // Never reached when the read faults: the next statement after a claimed fault does not run.
        sys.Print("after fault {v}\n", (v)) else {}
        var after := sys.Stdout()
        after.Flush() else {}
        held.Store(2, atomic.Release)
    }
    r.Release()
    proc.Exit(0)
}

RunChildIfRequested(sys: &System): bool {
    if sys.args.Len() <= 2 {
        return false
    }
    mode := sys.args[2]
    if mode == "claimed" {
        FaultChild(sys, true, false)
    } else if mode == "claimed-locked" {
        FaultChild(sys, true, true)
    } else if mode == "unclaimed" {
        FaultChild(sys, false, false)
    } else if mode == "overflow" {
        InstallFilter()
        _ = Overflow(1)
        proc.Exit(6)
    } else if mode == "guard" {
        InstallFilter()
        // The whole task slot, guard page and stack pointer included, is claimed: only rule 1's `Stack` exception
        // keeps this fault from ending with status 71.
        g := GuardPageAddr()
        lo := g & ~(RegionBytes - 1)
        hi := (u64(runtime.StackBounds().hi) + RegionBytes - 1) & ~(RegionBytes - 1)
        if !Claim(lo, hi - lo, ClaimKind.VmStack, OwnerCluster, OwnerAgent) {
            proc.Exit(4)
        }
        // Flushed just before the read, so the parent knows the report is the read's: a prologue check's says "stack
        // limit" too.
        sys.Print("guard read\n") else {}
        var w := sys.Stdout()
        w.Flush() else {}
        var v: u64 = 0
        unsafe "invariant: g is in the guard page below the running task's stack, never committed, so the read is a Stack fault and this child process ends there; established by: GuardPageAddr above" {
            v = raw.Read[u64](raw.FromAddr[u64](Trunc[uint](g)))
        }
        // Never reached: the read keeps v live so it is not dropped.
        proc.Exit(if v == 0 { 7 } else { 8 })
    } else if mode == "uninstalled" {
        InstallFilter()
        if !UninstallFilter() || FilterInstalled() {
            proc.Exit(2)
        }
        r := vm.Reservation.ReserveRegion(RegionBytes) else {
            proc.Exit(3)
        }
        if !Claim(r.Base(), RegionBytes, ClaimKind.CageObject, OwnerCluster, OwnerAgent) {
            proc.Exit(4)
        }
        var v: u64 = 0
        unsafe "invariant: r is reserved uncommitted memory; read faults deliberately and exits under Mk after UninstallFilter; established by: ReserveRegion" {
            v = raw.Read[u64](raw.FromAddr[u64](Trunc[uint](r.Base() +% 8)))
        }
        proc.Exit(if v == 0 { 7 } else { 8 })
    } else if mode == "reinstalled" {
        InstallFilter()
        if !ReleaseFilter() || FilterInstalled() {
            proc.Exit(2)
        }
        FaultChild(sys, true, false)
    } else if mode == "row-claim" {
        // One past the claim table's last slot is the sinks' first word in TableWords: a bounds panic, never a view.
        // relaxed; pairs with nothing: only the access's bounds check matters here
        _ = ClaimOwner(ClaimSlots).Load(atomic.Relaxed)
        proc.Exit(5)
    } else if mode == "row-sink" {
        // Sink -1 would be claim words (its cluster word slot 4083's range): a bounds panic.
        // relaxed; as above
        _ = SinkCluster(-1).Load(atomic.Relaxed)
        proc.Exit(5)
    } else if mode == "row-diag" {
        // One past sink 0's buffer is sink 1's cluster word: a bounds panic.
        // relaxed; as above
        _ = SinkDiagWord(0, DiagWords).Load(atomic.Relaxed)
        proc.Exit(5)
    } else if mode == "row-diag-slice" {
        // Sink -1's buffer would be the claim table's last words: a bounds panic.
        _ = SinkDiag(-1)
        proc.Exit(5)
    }
    return true
}

RunChild(sys: &System, mode: str): ?proc.Output from sys {
    out := proc.Run(sys.arena, sys.io, [sys.args[0], sys.args[1], mode][..], b"", 1 << 20) else {
        return none
    }
    return some(out)
}

// The address the child printed, in decimal, before it faulted.
ExpectedAddr(out: &proc.Output): ?u64 {
    text := str.From(out.stdout) else {
        return none
    }
    for line in text.Lines() {
        if line.StartsWith("expect ") {
            var v: u64 = 0
            for c in line["expect ".Len()..].Trim().AsBytes() {
                if c < 48 || c > 57 {
                    return none
                }
                v = v *% 10 +% u64(c - 48)
            }
            return some(v)
        }
    }
    return none
}

test "fault claim table: claim, lookup at both ends, reown, unclaim; misaligned ranges refused" {
    r := vm.Reservation.ReserveRegion(RegionBytes).Must()
    defer r.Release()
    base := r.Base()
    Assert(!Claim(base +% 4096, RegionBytes, ClaimKind.CageData, OwnerCluster, OwnerAgent))
    Assert(!Claim(base, 4096, ClaimKind.CageData, OwnerCluster, OwnerAgent))
    Assert(!Claim(base, 0, ClaimKind.CageData, OwnerCluster, OwnerAgent))
    Assert(Lookup(base).IsNone())
    Assert(Claim(base, RegionBytes, ClaimKind.CageData, OwnerCluster, NoAgent))
    lo := Lookup(base).Must()
    Assert(lo.kind == ClaimKind.CageData && lo.cluster == OwnerCluster && lo.agent == NoAgent)
    hi := Lookup(base +% RegionBytes -% 1).Must()
    Assert(hi.cluster == OwnerCluster)
    // One past the end is not this claim's.
    if past := Lookup(base +% RegionBytes) {
        Assert(past.cluster != OwnerCluster)
    }
    Assert(Reown(base, OwnerCluster, OwnerAgent))
    Assert(Lookup(base +% 8).Must().agent == OwnerAgent)
    Assert(Unclaim(base))
    Assert(Lookup(base).IsNone())
    Assert(!Unclaim(base))
    Assert(!Reown(base, 1, 1))
}

test "fault sinks: open, close, default sink for a cluster with none" {
    Assert(!OpenSink(0, none))
    Assert(OpenSink(OwnerCluster, some(12345)))
    s := SinkOf(OwnerCluster)
    Assert(s != 0)
    Assert(SinkHandle(s).Load(atomic.Acquire) == 12345)
    Assert(SinkOf(OwnerCluster +% 1) == 0)
    Assert(CloseSink(OwnerCluster))
    Assert(!CloseSink(OwnerCluster))
    Assert(SinkOf(OwnerCluster) == 0)
}

test "fault diagnostic: address, pc, code, region, cluster and agent, one line, within the buffer" {
    Assert(OpenSink(OwnerCluster, some(1)))
    defer {
        _ = CloseSink(OwnerCluster)
    }
    s := SinkOf(OwnerCluster)
    hit := ClaimHit(kind: ClaimKind.VmStack, cluster: OwnerCluster, agent: OwnerAgent)
    n := FormatDiag(s, 0x0000_1234_5678_9ABC, 0x7FF6_0000_0000_0010, hit)
    var bytes: [192]u8 = [0; 192]
    words := SinkDiag(s)
    for i in 0..n {
        bytes[i] = Trunc[u8](words[i >> 3] >> (Cast[u64](i & 7) * 8))
    }
    want := "octavian: fault at a claimed address, exit 71: addr=0x0000123456789abc pc=0x7ff6000000000010 code=none region=vm-stack cluster=48879 agent=7\n"
    Assert(n == want.Len())
    Assert(str.From(bytes[..n]).Must() == want)
    none_agent := ClaimHit(kind: ClaimKind.CageObject, cluster: 0, agent: NoAgent)
    m := FormatDiag(0, 0, 0, none_agent)
    Assert(m > 0 && m <= DiagWords * 8)
}

test "fault tables: a slot, sink or diagnostic word past its own table or row is a bounds panic, never a word of another" (sys: &System) {
    if RunChildIfRequested(sys) {
        return
    }
    for mode in ["row-claim", "row-sink", "row-diag", "row-diag-slice"] {
        out := RunChild(sys, mode) else {
            Assert(false)
            return
        }
        Assert(out.code == 101)
        // The panic line itself: this test's name, in the backtrace, says "bounds" too.
        Assert(Contains(out.stderr, "panic: bounds at "))
    }
    // The tables' edge words are each their own: the last claim slot's owner, sink 0's cluster word, the last sink's
    // last diagnostic word; only the views' addresses are compared.
    last_owner := raw.Addr(raw.Of(ClaimOwner(ClaimSlots - 1)))
    first_sink := raw.Addr(raw.Of(SinkCluster(0)))
    last_diag := raw.Addr(raw.Of(SinkDiagWord(SinkSlots - 1, DiagWords - 1)))
    Assert(first_sink == last_owner + 8)
    Assert(last_diag == first_sink + Cast[uint](SinkSlots * SinkStride - 1) * 8)
    Assert(SinkDiag(SinkSlots - 1).Len() == DiagWords)
}

test "SX28: a fault at a claimed address ends the process with status 71 and the diagnostic; the next statement does not run (SX29)" (sys: &System) {
    if RunChildIfRequested(sys) {
        return
    }
    out := RunChild(sys, "claimed") else {
        Assert(false)
        return
    }
    Assert(out.code == 71)
    Assert(Contains(out.stderr, ClaimedLine))
    Assert(DiagAddr(out.stderr).Must() == ExpectedAddr(&out).Must())
    Assert(Contains(out.stderr, " region=cage-object cluster=48879 agent=7\n"))
    Assert(!Contains(out.stdout, "after fault"))
}

test "SX28: a fault at an unclaimed address in a Mk task, and a stack overflow, end with Mk's report" (sys: &System) {
    if RunChildIfRequested(sys) {
        return
    }
    un := RunChild(sys, "unclaimed") else {
        Assert(false)
        return
    }
    Assert(un.code == 101)
    Assert(Contains(un.stderr, "invalid memory access"))
    Assert(!Contains(un.stderr, ClaimedLine))
    Assert(!Contains(un.stdout, "after fault"))
    ov := RunChild(sys, "overflow") else {
        Assert(false)
        return
    }
    // Mk's prologue check reports a deep recursion before any guard page is reached.
    Assert(ov.code == 101)
    Assert(Contains(ov.stderr, "stack limit"))
    Assert(!Contains(ov.stderr, ClaimedLine))
    // A touch of the task's guard page is a `Stack` fault: the filter passes it to Mk's report though the whole slot
    // is claimed (rule 1).
    gd := RunChild(sys, "guard") else {
        Assert(false)
        return
    }
    Assert(gd.code == 101)
    // Mk reports a `Stack` fault as "stack limit"; "stack overflow" is only this
    // test's own name, in a dev build's backtrace. The child's line shows the read was reached.
    Assert(Contains(gd.stdout, "guard read"))
    Assert(Contains(gd.stderr, "panic: stack limit"))
    Assert(!Contains(gd.stderr, ClaimedLine))
}

test "SX30: the filter runs and ends the process while another task holds the claim table's writer lock" (sys: &System) {
    if RunChildIfRequested(sys) {
        return
    }
    out := RunChild(sys, "claimed-locked") else {
        Assert(false)
        return
    }
    Assert(out.code == 71)
    Assert(Contains(out.stderr, ClaimedLine))
    Assert(!Contains(out.stdout, "after fault"))
}

// The module the fault filter lives in imports only what takes no Io and no `std.sync`
// lock: its own member's lower modules and std's atomics, raw words and runtime. An import of an Io-taking or locking
// module (std.sync, std.fs, std.proc, std.time, std.task, ...) fails here.
test "A20: oct_platform.fault imports only its lock-free, allocation-free dependencies" (sys: &System) {
    var root := "."
    for c in [".", "..", "../..", "../../.."] {
        probe := sys.arena.Fmt("{c}/engine/platform/fault/filter.mk", (c)).Must()
        match fs.Stat(sys.io, probe) {
            ok(_) {
                root = c
                break
            }
            err(_) {}
        }
    }
    allowed := ["native", "vm", "std.atomic", "std.raw", "std.runtime"]
    dir := sys.arena.Fmt("{r}/engine/platform/fault", (r: root)).Must()
    var d := fs.Dir.Open(sys.io, dir) else {
        Assert(false)
        return
    }
    defer d.Close()
    var files := 0
    for {
        next := d.Next(sys.arena, sys.io) else {
            Assert(false)
            return
        }
        ent := next else {
            break
        }
        name := ent.name.Str() else {
            continue
        }
        if ent.is_dir || !name.EndsWith(".mk") || name.StartsWith("tests_") {
            continue
        }
        path := sys.arena.Fmt("{d}/{n}", (d: dir, n: name)).Must()
        text := fs.ReadText(sys.arena, sys.io, path) else {
            Assert(false)
            return
        }
        files += 1
        var mem_uses := 0
        for line in text.Lines() {
            if name == "words.mk" && line.Has("mem.") {
                mem_uses += 1
                Assert(line == "var TableWords: [TableLen]atomic.Atomic[u64] = mem.Zeroed[[TableLen]atomic.Atomic[u64]]()")
            }
            if !line.StartsWith("import ") {
                continue
            }
            m := line["import ".Len()..].Trim()
            // words.mk uses mem.Zeroed only in its static table initializer.
            var ok := m == "std.mem" && name == "words.mk"
            for a in allowed {
                if m == a {
                    ok = true
                }
            }
            Assert(ok)
        }
        if name == "words.mk" {
            Assert(mem_uses == 1)
        }
    }
    // fault.mk, claim.mk, filter.mk and words.mk at least.
    Assert(files >= 4)
}

test "fault filter: RemoveFaultFilter supports repeated install/release cycles and child uninstall/reinstall (O10)" (sys: &System) {
    if RunChildIfRequested(sys) {
        return
    }
    Assert(!FilterInstalled())
    Assert(!ReleaseFilter())
    Assert(!UninstallFilter())
    // 40 cycles exceed the old 16-filter cap if RemoveFaultFilter were not freeing slots.
    for _ in 0..40 {
        InstallFilter()
        Assert(FilterInstalled())
        InstallFilter()
        Assert(!ReleaseFilter())
        Assert(FilterInstalled())
        Assert(ReleaseFilter())
        Assert(!FilterInstalled())
    }
    InstallFilter()
    InstallFilter()
    Assert(UninstallFilter())
    Assert(!FilterInstalled())
    Assert(!UninstallFilter())

    // Child proves a removed filter no longer claims faults (exits 101), and re-installing claims again (exits 71).
    un := RunChild(sys, "uninstalled") else {
        Assert(false)
        return
    }
    Assert(un.code == 101 && !Contains(un.stderr, ClaimedLine))

    re := RunChild(sys, "reinstalled") else {
        Assert(false)
        return
    }
    Assert(re.code == 71 && Contains(re.stderr, ClaimedLine))
}

test "fault diagnostic: CodeMapLookup attributes JIT code ranges in FormatDiag and LastCodeFault (O10)" {
    cs := vm.CodeSpace.New(1).Must()
    defer cs.Release()
    var g := cs.Lock()
    c := g.NewChunk().Must().chunk
    base := c.Base()
    ranges := [vm.CodeRange(start: base, end: base +% 0x100, code_index: 42, cluster_id: 3)]
    snap := vm.CodeMapSnapshot.Of(ranges[..]).Must()
    _ = g.Publish(&snap).Must()
    g.Unlock()

    Assert(OpenSink(OwnerCluster, some(1)))
    defer {
        _ = CloseSink(OwnerCluster)
    }
    s := SinkOf(OwnerCluster)
    hit := ClaimHit(kind: ClaimKind.CageObject, cluster: OwnerCluster, agent: OwnerAgent)
    n := FormatDiag(s, 0x0000_1234_5678_9ABC, base +% 0x2A, hit)
    var bytes: [192]u8 = [0; 192]
    words := SinkDiag(s)
    for i in 0..n {
        bytes[i] = Trunc[u8](words[i >> 3] >> (Cast[u64](i & 7) * 8))
    }
    line := str.From(bytes[..n]).Must()
    Assert(line.Find(" code=3:42+0x2a ").IsSome())
    Assert(n <= DiagWords * 8)

    // Outside published ranges still reports code=none.
    m := FormatDiag(s, 0x0000_1234_5678_9ABC, base +% 0x200, hit)
    for i in 0..m {
        bytes[i] = Trunc[u8](words[i >> 3] >> (Cast[u64](i & 7) * 8))
    }
    Assert(str.From(bytes[..m]).Must().Find(" code=none ").IsSome())

    // Lock-free crash-word attribution for unclaimed faults in JIT code.
    ClearLastCodeFault()
    Assert(LastCodeFault().IsNone())
    cr := vm.CodeMapLookup(base +% 0x2A).Must()
    RecordCodeFault(base +% 0x2A, cr)
    rec := LastCodeFault().Must()
    Assert(rec.pc == base +% 0x2A && rec.cluster_id == 3 && rec.code_index == 42 && rec.offset == 0x2A)
    ClearLastCodeFault()
    Assert(LastCodeFault().IsNone())
}
