// Why: cluster fault filters, single-process marking carriers, simulated-Io engines, and conservative-scan refusal need end-to-end tests.
// What: tests for cage fault exit code 71 diagnostics, marking-carrier reuse, Options.simulated, and absence of conservative scanning.
// How: spawns child fault probes and inspects Engine.MarkingCarrierCount under native and simulated configurations.

import oct_heap.cage
import oct_platform.fault
import oct_platform.vm
import std.atomic
import std.fs
import std.proc
import std.sim

ApiContains(hay: []u8, needle: str): bool {
    s := str.From(hay) else {
        return false
    }
    return s.Find(needle).IsSome()
}

// The child: makes a cluster, checks the filter is added, and reads the cage's image region, reserved and never
// committed, through the safe accessor.
BodyFaultsInCage(e: mut Engine, sc: &Scope, a: &Arena into sc) {
    _ = sc
    cl := e.NewCluster(a, ClusterOptions.Default()) else {
        proc.Exit(3)
    }
    if !fault.FilterInstalled() {
        cl.Close(e)
        proc.Exit(4)
    }
    b := cl.cage_val.ReadObjectByte(cage.DefaultImageRegionStart)
    // Never reached: the read faults at a claimed address. Use `b` in the exit code so
    // LLVM under --release cannot dead-code-eliminate the faulting load.
    cl.Close(e)
    proc.Exit(if b == 0 { 5 } else { 8 })
}

test "L2-01: octavian's first cluster adds the fault filter; a fault in its cage ends the process with status 71 and the diagnostic" (sys: &System) {
    if sys.args.Len() > 2 && sys.args[2] == "cluster-fault" {
        Run[&Arena](sys.arena, sys.io, Options.Default(), sys.arena, BodyFaultsInCage) else {
            proc.Exit(6)
        }
        proc.Exit(7)
    }
    out := proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], "cluster-fault"], b"", 1 << 20) else {
        Assert(false)
        return
    }
    Assert(out.code == 71)
    Assert(ApiContains(out.stderr, "octavian: fault at a claimed address, exit 71: addr="))
    Assert(ApiContains(out.stderr, " region=cage-object cluster=1 agent=none\n"))
}

// What one engine saw of its marking carrier.
struct MarkingSeen {
    count: atomic.Atomic[u32]
    made: atomic.Atomic[u32]
    ran: atomic.Atomic[u32]
}

NewMarkingSeen(): MarkingSeen {
    return MarkingSeen(count: atomic.Atomic[u32].New(9), made: atomic.Atomic[u32].New(9), ran: atomic.Atomic[u32].New(0))
}

MarkOnCarrier(st: &MarkingSeen) {
    // release; pairs with the test's acquire load after Run returns
    st.ran.Store(1, atomic.Release)
}

BodyMarking(e: mut Engine, sc: &Scope, st: &MarkingSeen into sc) {
    _ = sc
    // release; pairs with the test's acquire loads after Run returns
    st.count.Store(Trunc[u32](Cast[u64](e.MarkingCarrierCount())), atomic.Release)
    // The table already holds the marking carrier: Run made it or reused it, and this acquisition makes none.
    // Only a native engine asks: the table never holds a simulated Io.
    if e.MarkingCarrierCount() == 0 {
        st.made.Store(0, atomic.Release)
    } else {
        acq := vm.CarrierTable.Acquire(e.Io(), vm.CarrierKind.GcHelper0) else {
            return
        }
        st.made.Store(if acq.created { 1 } else { 0 }, atomic.Release)
    }
    // A task runs on the Io the marking helpers get.
    mio := e.MarkingIo()
    scope m := mio.Scope() {
        m.go MarkOnCarrier(st)
    }
}

test "L2-21: the marking carrier is made once per process and reused by a second engine" (sys: &System) {
    first := NewMarkingSeen()
    Run[&MarkingSeen](sys.arena, sys.io, Options.Default(), &first, BodyMarking) else {
        Assert(false)
        return
    }
    second := NewMarkingSeen()
    Run[&MarkingSeen](sys.arena, sys.io, Options.Default(), &second, BodyMarking) else {
        Assert(false)
        return
    }
    Assert(first.count.Load(atomic.Acquire) == 1 && second.count.Load(atomic.Acquire) == 1)
    Assert(first.ran.Load(atomic.Acquire) == 1 && second.ran.Load(atomic.Acquire) == 1)
    // Each engine found the carrier its Run took already in the table: made once, reused by the second.
    Assert(first.made.Load(atomic.Acquire) == 0 && second.made.Load(atomic.Acquire) == 0)
}

test "L2-21: an engine under Options.simulated makes no marking carrier and runs its helpers on its own Io" (sys: &System) {
    var world := sim.Sim.New(sys.arena, 7) else {
        Assert(false)
        return
    }
    defer world.Free()
    st := NewMarkingSeen()
    Run[&MarkingSeen](sys.arena, world.Io(), Options(simulated: true, checks: NoChecks, coverage: 0, nursery_blocks: 0, cluster_inbox_slots: 0), &st, BodyMarking) else {
        Assert(false)
        return
    }
    Assert(st.count.Load(atomic.Acquire) == 0)
    Assert(st.ran.Load(atomic.Acquire) == 1)
}

// Conservative scanning for C hosts is not offered. No cluster
// hooks block carries the C-host trace hook it would use, and no source of `octavian`'s API names such an option.
test "RT2: no engine option turns on conservative scanning while MKH-41's rest is open" (sys: &System) {
    hooks := BuildClusterHooks(1, 0, 0)
    Assert(hooks.heap.trace_c_host.IsNone())
    var root := "."
    for c in [".", "..", "../..", "../../.."] {
        probe := sys.arena.Fmt("{c}/engine/api/octavian.mk", (c)).Must()
        match fs.Stat(sys.io, probe) {
            ok(_) {
                root = c
                break
            }
            err(_) {}
        }
    }
    dir := sys.arena.Fmt("{r}/engine/api", (r: root)).Must()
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
        text := fs.ReadText(sys.arena, sys.io, sys.arena.Fmt("{d}/{n}", (d: dir, n: name)).Must()) else {
            Assert(false)
            return
        }
        files += 1
        Assert(text.Find("conservative").IsNone() && text.Find("Conservative").IsNone())
    }
    Assert(files > 0)
}
