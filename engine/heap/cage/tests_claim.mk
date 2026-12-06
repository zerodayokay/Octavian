// Why: verifies that cage ranges are registered with the platform fault filter and out-of-bounds null-region faults terminate cleanly with status 71.
// What: tests for fault-filter claim registration/release and child-process verification of null-region trap diagnostics.
// How: re-executes the test binary in a subprocess to trigger a controlled null-region read and asserts exit code 71 and the diagnostic message.

import oct_platform.fault
import oct_platform.vm
import std.proc
import std.raw

const ClaimCluster: u32 = 4242

ClaimContains(hay: []u8, needle: str): bool {
    s := str.From(hay) else {
        return false
    }
    return s.Find(needle).IsSome()
}

// SX29's corruption: a cell index whose high bits are lost decodes into the null region, the first 2^19 indexes.
CorruptIndex(index: u32): u32 {
    return index & 0x7FFFF
}

// The child: reserves a cage, adds the filter, decodes a corrupted index and reads it, then reports that it went on.
NullRegionChild(sys: &System) {
    fault.InstallFilter()
    var tbl := vm.ReservationTable.New(sys.arena)
    c := Cage.Reserve(mut tbl, ClaimCluster, vm.ClusterPreset.Compact, DefaultImageRegionSize) else {
        proc.Exit(3)
    }
    good := (c.FirstHeapChunk() << 19) + 0x1234
    addr := c.Decode(CorruptIndex(good))
    if addr -% c.ObjBase() >= NullRegionSize {
        proc.Exit(4)
    }
    sys.Print("expect {a}\n", (a: addr)) else {}
    var w := sys.Stdout()
    w.Flush() else {}
    // A deliberate fault: the next statement must not run.
    var v: u64 = 0
    unsafe "invariant: addr is in this cage's null region, reserved and never committed (SX7), so the read faults and this child process ends there; established by: Cage.Reserve above and the null-region check above" {
        v = raw.Read[u64](raw.FromAddr[u64](Trunc[uint](addr)))
    }
    // Never reached: no instruction after a claimed fault runs (SX29).
    sys.Print("after fault {v}\n", (v)) else {}
    var after := sys.Stdout()
    after.Flush() else {}
    c.Release(mut tbl)
    tbl.Close()
    proc.Exit(0)
}

test "cage ranges are claimed while reserved and unclaimed on release" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    c := Cage.Reserve(mut tbl, ClaimCluster, vm.ClusterPreset.Compact, DefaultImageRegionSize).Must()
    obj := fault.Lookup(c.ObjBase()).Must()
    Assert(obj.kind == fault.ClaimKind.CageObject && obj.cluster == ClaimCluster && obj.agent == fault.NoAgent)
    // The null region, the usable cage's last byte and the high guard's last byte are all the object cage's claim.
    Assert(fault.Lookup(c.ObjBase() +% NullRegionSize -% 1).Must().kind == fault.ClaimKind.CageObject)
    Assert(fault.Lookup(c.ObjBase() +% ObjectGuardStart).Must().kind == fault.ClaimKind.CageObject)
    Assert(fault.Lookup(c.ObjBase() +% ObjectCageTotalSize -% 1).Must().kind == fault.ClaimKind.CageObject)
    data := fault.Lookup(c.DataBase() +% c.DataTotalSize() -% 1).Must()
    Assert(data.kind == fault.ClaimKind.CageData && data.cluster == ClaimCluster)
    obj_base := c.ObjBase()
    data_base := c.DataBase()
    c.Release(mut tbl)
    if hit := fault.Lookup(obj_base) {
        Assert(hit.cluster != ClaimCluster)
    }
    if hit := fault.Lookup(data_base) {
        Assert(hit.cluster != ClaimCluster)
    }
}

test "SX28, SX29: a corrupted index decoding into the cage's null region ends the process with status 71 and the diagnostic" (sys: &System) {
    if sys.args.Len() > 2 && sys.args[2] == "null-region" {
        NullRegionChild(sys)
        return
    }
    out := proc.Run(sys.arena, sys.io, [sys.args[0], sys.args[1], "null-region"][..], b"", 1 << 20) else {
        Assert(false)
        return
    }
    Assert(out.code == 71)
    text := str.From(out.stdout).Must()
    at := text.Find("expect ").Must()
    var addr: u64 = 0
    for ch in text[at + 7..].Trim().AsBytes() {
        if ch < 48 || ch > 57 {
            break
        }
        addr = addr *% 10 +% u64(ch - 48)
    }
    Assert(addr != 0)
    Assert(ClaimContains(out.stderr, "octavian: fault at a claimed address, exit 71: addr="))
    var hex: [16]u8 = [0; 16]
    for i in 0..16 {
        d := Trunc[u8]((addr >> (Cast[u64](15 - i) * 4)) & 0xF)
        hex[i] = if d < 10 { 48 + d } else { 87 + d }
    }
    Assert(ClaimContains(out.stderr, sys.arena.Fmt("addr=0x{h} ", (h: str.From(hex[..]).Must())).Must()))
    Assert(ClaimContains(out.stderr, " region=cage-object cluster=4242 agent=none\n"))
    Assert(!ClaimContains(out.stdout, "after fault"))
}
