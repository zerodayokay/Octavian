// Why: Helios code blinding must require real cluster entropy and refuse unseeded activation.
// What: tests verifying prepared Helios uses native cluster entropy and refuses unseeded activation while keeping Ray available.
// How: runs a fold function under native and unseeded cluster configurations and checks Helios admission.

import oct_base.bits
import oct_base.hash
import oct_heap.trusted
import oct_heap.word
import oct_jit.rt
import oct_object.protector
import oct_platform.vm
import std.atomic
import std.sim

AdmitNativeHelios(w: mut Inside, p: mut &Probe) {
    CheckHeliosEntropy(w, *p, true)
}

RefuseUnseededHelios(w: mut Inside, p: mut &Probe) {
    CheckHeliosEntropy(w, *p, false)
}

CheckHeliosEntropy(w: mut Inside, p: &Probe, expected: bool) {
    first := w.Eval("seed-fold.js", "'use strict'; function seedFold() { return 17 + 19; } seedFold();") else {
        p.That(false)
        return
    }
    p.That(first == word.BoxInt32(36))
    atom := Atom(mut w.env, "seedFold") else {
        p.That(false)
        return
    }
    function := RjeFunctionIndex(mut w.env, atom) else {
        p.That(false)
        return
    }
    verified := w.env.code.States().Verified(function) else {
        p.That(false)
        return
    }
    image := verified.Ref()
    before := w.env.code.AllocatedCount()
    w.env.realm.EnsureCodeDepCommitted(before) else {
        p.That(false)
        return
    }
    script_seed := SecretOf(some(7))
    p.That(w.env.realm.ReadCodeDep(before) == protector.DepUnvalidated &&
        w.env.s.secret.k0 == script_seed.k0 && w.env.s.secret.k1 == script_seed.k1)
    seed := w.env.code.ClusterJitSeed(w.env.s.c)
    p.That(seed.IsSome() == expected)
    if expected {
        base := w.env.s.agent_cx.cage_base
        w.env.s.agent_cx.cage_base = 0
        refused := match rt.StageActiveHeliosRealmDep(w.a, mut w.env, function, image) {
            err(vm.RangeError) { true }
            ok(owner) {
                _ = owner.Close(0)
                false
            }
            _ { false }
        }
        w.env.s.agent_cx.cage_base = base
        p.That(refused && w.env.code.AllocatedCount() == before &&
            w.env.realm.ReadCodeDep(before) == protector.DepUnvalidated)
    }
    match rt.StageActiveHeliosRealmDep(w.a, mut w.env, function, image) {
        err(vm.Unsupported) { p.That(!expected) }
        ok(stage) {
            var owner := stage
            p.That(expected && CheckHeliosEntropyArtifact(&owner, w.a, function, image, before, seed))
            valid := owner.ValidatePending() else { false }
            closed := owner.Close(1)
            p.That(valid && closed)
        }
        _ { p.That(false) }
    }
    if expected {
        p.That(w.env.code.AllocatedCount() == before + 1 && w.env.realm.ReadCodeDep(before) == protector.DepInvalid)
        p.That(w.env.code.GetCodeObject(before).IsNone())
    } else {
        p.That(w.env.code.AllocatedCount() == before && w.env.realm.ReadCodeDep(before) == protector.DepUnvalidated)
    }
    entry := w.env.code.GetFunction(function) else {
        p.That(false)
        return
    }
    p.That(entry.Kind() == trusted.CodeKindRay)
    next := w.Eval("seed-fold.js", "seedFold()") else { word.Exc }
    p.That(next == word.BoxInt32(36) && w.TakeException() == word.Undefined)
}

CheckHeliosEntropyArtifact(owner: &rt.ActiveHeliosRealmDep, a: &Arena, function: u32, image: trusted.ImageRef,
    index: u32, seed: ?hash.Secret): bool {
    secret := seed else { return false }
    artifact := owner.Compile(a) else { return false }
    fold := artifact.Fold()
    if fold.FunctionIndex() != function || fold.Image().Addr() != image.Addr() || fold.Reservation().Index() != index {
        return false
    }
    native := fold.Native()
    storage := native.Storage()
    // The second RIP-relative pool read starts seven bytes into the body.
    rip := native.body + 14
    disp := bits.ReadU32LE(storage, rip - 4) else { return false }
    mask := bits.ReadU64LE(storage, rip + int(Trunc[i32](disp))) else { return false }
    var input: [8]u8 = [76, 72, 70, 1, 0, 0, 0, 0]
    return bits.WriteU32LE(mut input[..], 4, index) && mask == hash.Sip13Bytes64(input[..], secret)
}

view struct HeliosEntropyCase {
    body: InsideBody[&Probe]
    probe: &Probe
    a: &Arena
    lockdown: bool
}

HeliosEntropyRoot(e: mut Engine, sc: &Scope, p: &HeliosEntropyCase into sc) {
    _ = sc
    var opts := ClusterOptions.Default()
    opts.lockdown = p.lockdown
    var cluster := e.NewClusterWithTable(p.a, opts, true) else {
        p.probe.That(false)
        return
    }
    var probe := p.probe
    census := cluster.Enter(&*e, p.a, some(7), mut probe, p.body) else {
        probe.That(false)
        cluster.Close(e)
        return
    }
    probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    cluster.Close(e)
}

RunHeliosEntropyCase(sys: &System, io: Io, opts: Options, lockdown: bool, body: InsideBody[&Probe]): EngineError!bool {
    probe := Probe(seen: atomic.Atomic[u32].New(0), failed: atomic.Atomic[u32].New(0), census_blocks: atomic.Atomic[u64].New(99))
    p := HeliosEntropyCase(body: body, probe: &probe, a: sys.arena, lockdown: lockdown)
    try Run(sys.arena, io, opts, &p, HeliosEntropyRoot)
    return probe.AllHeld() && probe.census_blocks.Load(atomic.Relaxed) == 0
}

test "L-504 prepared Helios fold uses the real cluster's native entropy" (sys: &System) {
    Assert(try RunHeliosEntropyCase(sys, sys.io, Options.Default(), false, AdmitNativeHelios))
}

test "L-504 active Helios refuses absent entropy and leaves the Ray fold available" (sys: &System) {
    var opts := Options.Default()
    opts.simulated = true
    Assert(try RunHeliosEntropyCase(sys, sys.io, opts, false, RefuseUnseededHelios))
    var world := sim.Sim.New(sys.arena, 7).Must()
    defer world.Free()
    Assert(DrawClusterJitSeed(world.Io()).IsNone())
    Assert(try RunHeliosEntropyCase(sys, world.Io(), opts, false, RefuseUnseededHelios))
    Assert(try RunHeliosEntropyCase(sys, sys.io, Options.Default(), true, RefuseUnseededHelios))
    Assert(RunInside(sys, RefuseUnseededHelios))
}
