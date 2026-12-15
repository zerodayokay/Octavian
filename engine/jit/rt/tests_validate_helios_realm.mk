// Why: Realm-backed Helios NoDebug staging needs tests verifying real Realm dependency transitions, active Env borrowing, and sealing checks.
// What: Tests for StagedHeliosRealmDep and ActiveHeliosRealmDep lifecycle, seed validation, and SealHeliosValidateFold checks.
// How: Exercises real Realm dependency bytes under the code lock, tests forged/stale Env refusals, and verifies sealed instruction/pool bounds.

import glint
import helios_x64
import layout
import oct_base.bits
import oct_base.hash
import oct_exec.runtime
import oct_front.lumen
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.protector
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.vm
import masm
import masm_x64

RefusesHeliosDepLock(table: &trusted.CodeTable, r: &trusted.PreparedCodeObjectReservation,
    index: u32, image: trusted.ImageRef): bool {
    held := table.LockPreparedHeliosDep(r, index, image) else { return true }
    held.Unlock()
    return false
}

RefusesInstalledHelios(table: &trusted.CodeTable, r: &trusted.PreparedCodeObjectReservation,
    index: u32, image: trusted.ImageRef, start: u64): bool {
    held := table.LockInstalledHelios(r, index, image, start) else { return true }
    held.Unlock()
    return false
}

test "J32 real Realm NoDebug uses the issuing code lock and the RealmRecord dependency bytes" (sys: &System) {
    a := sys.arena
    var reservations := vm.ReservationTable.New(a)
    defer reservations.Close()
    var space := trusted.TrustedSpace.New(a, mut reservations, 41, 2 * 1024 * 1024).Must()
    var pool := trusted.TrustedPool.New(mut space, &reservations)
    var alloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    var shapes := shape.ShapeSpace.New(&pool, &alloc, 4096, 32, cx.NoChecksHooks).Must()
    secret := hash.Secret.New(13, 19)
    proto := realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)
    var live := realm.Realm.New(a, &shapes, none, 7, 0, 1, proto, secret).Must()
    var foreign_realm := realm.Realm.New(a, &shapes, none, 7, 0, 1, proto, secret).Must()
    var unassigned := realm.Realm.New(a, &shapes, none, 8, 0, 0, proto, secret).Must()
    var context := cx.NewCx()
    context.agent_id = live.AgentId()
    runtime.EnterRealm(mut context, &live)
    location := (record: live.RecordAddr(), deps: live.RecordWord(0))
    Assert(u64(context.realm) == location.record && live.AgentId() == 1)
    Assert(location.deps != 0 && foreign_realm.RecordWord(0) != location.deps)

    (table, cap) := trusted.CodeTable.NewPreparedWithVerifyCap(1024, 16).Must()
    (table: other_table, cap: other_cap) := trusted.CodeTable.NewPreparedWithVerifyCap(1024, 16).Must()
    var code := table
    var other := other_table
    rec := glint.DrvVerifiedFunction(a, "'use strict'; function fold() { return 17 + 19 }").Must()
    function := lumen.MakeFunction(mut code, &alloc, a, &rec).Must()
    unverified := lumen.MakeFunction(mut code, &alloc, a, &rec).Must()
    alien := lumen.MakeFunction(mut other, &alloc, a, &rec).Must()
    _ = lumen.MakeFunction(mut other, &alloc, a, &rec).Must()
    Assert(function == alien)
    Assert(FirstGlintTestVerify(a, &code, &cap, function) && FirstGlintTestVerify(a, &other, &other_cap, alien))
    image := code.States().Verified(function).Must().Ref()
    foreign_image := other.States().Verified(alien).Must().Ref()
    reservation := code.ReservePreparedCodeObject(trusted.CodeKindHeliosFn).Must()
    foreign_slot := other.ReservePreparedCodeObject(trusted.CodeKindHeliosFn).Must()
    wrong_kind := code.ReservePreparedCodeObject(trusted.CodeKindHeliosOsr).Must()
    Assert(reservation.Index() == foreign_slot.Index())
    Assert(RefusesInstalledHelios(&code, &reservation, function, image, 0x1000))
    Assert(RefusesInstalledHelios(&code, &foreign_slot, function, image, 0x1000))
    Assert(RefusesInstalledHelios(&code, &wrong_kind, function, image, 0x1000))
    Assert(RefusesInstalledHelios(&code, &reservation, function + code.CommittedLen(), image, 0x1000))
    Assert(RefusesHeliosDepLock(&code, &foreign_slot, function, image))
    Assert(RefusesHeliosDepLock(&other, &reservation, alien, foreign_image))
    Assert(RefusesHeliosDepLock(&code, &reservation, function, foreign_image))
    Assert(RefusesHeliosDepLock(&code, &reservation, unverified, image))
    Assert(RefusesHeliosDepLock(&code, &reservation, function + code.CommittedLen(), image))
    Assert(RefusesHeliosDepLock(&code, &wrong_kind, function, image))
    {
        held := code.LockPreparedHeliosDep(&reservation, function, image).Must()
        defer held.Unlock()
        Assert(held.Index() == reservation.Index())
    }
    Assert(code.CancelPreparedCodeObjectReservation(&reservation))
    Assert(RefusesInstalledHelios(&code, &reservation, function, image, 0x1000))
    Assert(RefusesHeliosDepLock(&code, &reservation, function, image))
    Assert(code.PreparedHeliosRayInput(&reservation, function).IsNone())
    Assert(live.ReadCodeDep(reservation.Index()) == protector.DepUnvalidated)
    Assert(code.CancelPreparedCodeObjectReservation(&wrong_kind))
    first_stage_slot := wrong_kind.Index() + 1
    Assert(other.CancelPreparedCodeObjectReservation(&foreign_slot))
    match StageHeliosRealmDep(a, mut code, mut live, function, foreign_image) {
        err(vm.RangeError) {}
        ok(refused) {
            _ = refused.Close(1)
            Assert(false)
        }
        _ { Assert(false) }
    }
    match StageHeliosRealmDep(a, mut code, mut live, unverified, image) {
        err(vm.RangeError) {}
        ok(refused) {
            _ = refused.Close(1)
            Assert(false)
        }
        _ { Assert(false) }
    }

    var stage := StageHeliosRealmDep(a, mut code, mut live, function, image).Must()
    slot := stage.Index()
    Assert(slot == first_stage_slot)
    Assert(stage.target.Location().record == location.record && stage.target.Location().deps == location.deps)
    folded := stage.CompileFold(a).Must()
    Assert(folded.Reservation().Index() == slot && folded.FunctionIndex() == function && folded.Image().Addr() == image.Addr())
    Assert(stage.target.Input().ReadInput().Must().image.Ref().Addr() == image.Addr())
    Assert(!other.CancelPreparedCodeObjectReservation(folded.Reservation()))
    Assert(stage.target.State().Must() == protector.DepUnvalidated)
    Assert(stage.Register().Must() && stage.target.State().Must() == protector.DepValid)
    Assert(!stage.Register().Must() && stage.target.State().Must() == protector.DepValid)
    Assert(foreign_realm.ReadCodeDep(slot) == protector.DepUnvalidated)
    Assert(stage.Break(2) && stage.target.State().Must() == protector.DepInvalid)
    Assert(!stage.Break(2) && !stage.Register().Must())
    Assert(stage.Close(3))
    Assert(live.ReadCommittedCodeDep(slot).Must() == protector.DepInvalid)
    Assert(live.ReadCommittedCodeDep(0xFFFF_FFFF).IsNone())
    Assert(live.ReadCodeDep(slot) == protector.DepInvalid && live.RecordWord(0) == location.deps)
    Assert(foreign_realm.ReadCodeDep(slot) == protector.DepUnvalidated)
    Assert(code.GetCodeObject(slot).IsNone() && code.GetFunction(function).Must().Kind() == trusted.CodeKindRay)

    var broken := StageHeliosRealmDep(a, mut code, mut live, function, image).Must()
    unused := broken.Index()
    Assert(broken.Break(3) && !broken.Register().Must())
    Assert(broken.Close(3))
    Assert(live.ReadCodeDep(unused) == protector.DepUnvalidated)
    var cleanup := StageHeliosRealmDep(a, mut code, mut live, function, image).Must()
    final := cleanup.Index()
    Assert(cleanup.Register().Must())
    Assert(cleanup.Close(4))
    Assert(live.ReadCodeDep(final) == protector.DepInvalid && code.GetCodeObject(final).IsNone())
    Assert(foreign_realm.ReadCodeDep(final) == protector.DepUnvalidated)

    occupied := final + 1
    no_cells: [0]u32 = []
    Assert(live.ValidateCode(occupied, &no_cells).Must())
    match StageHeliosRealmDep(a, mut code, mut live, function, image) {
        err(vm.RangeError) {}
        ok(refused) {
            _ = refused.Close(5)
            Assert(false)
        }
        _ { Assert(false) }
    }
    Assert(live.ReadCodeDep(occupied) == protector.DepValid)
    Assert(foreign_realm.ReadCodeDep(occupied) == protector.DepUnvalidated)

    var block := trusted.AgentBlock.NewUnpublished().Must()
    var agent := block.Split()
    poke := agent.AgentPoke()
    current := agent.CxMut()
    before := code.AllocatedCount()
    runtime.EnterRealm(mut *current, &unassigned)
    Assert(RefusesActiveHeliosDep(a, mut *current, poke, mut code, mut unassigned, secret, function, image))
    current.agent_id = live.AgentId()
    runtime.EnterRealm(mut *current, &live)
    // A copied Cx and a different Realm cannot reserve a slot, even with the live token and exact image.
    Assert(RefusesActiveHeliosDep(a, mut context, poke, mut code, mut live, secret, function, image))
    Assert(RefusesActiveHeliosDep(a, mut *current, poke, mut code, mut foreign_realm, secret, function, image))
    Assert(RefusesActiveHeliosDep(a, mut *current, poke, mut code, mut live, secret, function, foreign_image))
    current.agent_id = 2
    Assert(RefusesActiveHeliosDep(a, mut *current, poke, mut code, mut live, secret, function, image))
    current.agent_id = live.AgentId()
    Assert(code.AllocatedCount() == before)
    var active := BindActiveHeliosRealmDep(a, mut *current, poke, mut code, mut live, secret, function, image).Must()
    active_index := active.target.Input().Reservation().Index()
    active.context.realm = Trunc[uint](foreign_realm.RecordAddr())
    Assert(!active.ValidatePending().Must() && active.target.State().Must() == protector.DepUnvalidated)
    match active.Compile(a) {
        err(reason) { Assert(reason.kind == layout.CompileErrorKind.Verify) }
        ok(_) { Assert(false) }
    }
    active.context.realm = Trunc[uint](location.record)
    Assert(active.ValidatePending().Must() && active.target.State().Must() == protector.DepValid)
    Assert(!active.ValidatePending().Must())
    active.context.realm = 0
    Assert(active.Close(5))
    Assert(live.ReadCodeDep(active_index) == protector.DepInvalid && code.GetCodeObject(active_index).IsNone())
    Assert(foreign_realm.ReadCodeDep(active_index) == protector.DepUnvalidated)
    _ = block.Free()

    live.Release()
    foreign_realm.Release()
    unassigned.Release()
    _ = shapes.Release()
    Assert(code.FreeImages(&alloc) == 2 && other.FreeImages(&alloc) == 2)
    code.ReleaseWithVerifyCap(cap)
    other.ReleaseWithVerifyCap(other_cap)
    Assert(alloc.Release().leaked_blocks == 0)
    pool.Close()
    Assert(space.Teardown(mut reservations) == 0)
}

const ActiveHeliosTestSeed: hash.Secret = hash.Secret(k0: 0x1357_9BDF_2468_ACE0, k1: 0x5313_3C21_A054_F3EA)

test "J32 diagnostic Env lends the verified Helios slot with an independent fixture seed" (sys: &System) {
    var ck := string.Checks.New()
    try string.RunOnHeap(sys.arena, b"", hash.Secret.New(13, 19), ActiveHeliosTestEnv, mut ck)
    Assert(ck.AllHeld())
}

ActiveHeliosTestEnv(input: []u8, a: &Arena, s: mut string.StrHeap, h: &string.HeapEnv,
    ck: mut string.Checks): string.HeapError!void {
    var store := trusted.ClusterTrustedAlloc.New(h.pool, trusted.UnlimitedTrustedBytes)
    ss := shape.ShapeSpace.New(h.pool, &store, 4096, 64, cx.NoChecksHooks) else err {
        _ = store.Release()
        fail err
    }
    defer {
        kept := ss.Release()
        ck.That(store.Release().Excluding(kept).leaked_blocks == 0)
    }
    s.agent_cx.agent_id = 1
    var cycle := try halo.OldCycle.New(a, h.pool, 1, s.old.SweepEpoch(), 1024)
    defer cycle.Release()
    var r := try realm.Realm.New(a, &ss, none, 1, 0, 1, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), s.secret)
    defer r.Release()
    runtime.EnterRealm(mut *s.agent_cx, &r)
    defer { s.agent_cx.realm = 0 }
    names := try runtime.InternNames(mut *s, h.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    (table: created, cap) := try trusted.CodeTable.NewPreparedWithVerifyCap(32, 16)
    var table := created
    defer {
        _ = table.FreeImages(&store)
        table.ReleaseWithVerifyCap(cap)
    }
    rec := glint.DrvVerifiedFunction(a, "'use strict'; function fold() { return 17 + 19 }") else { fail vm.RangeError }
    index := lumen.MakeFunction(mut table, &store, a, &rec) else { fail vm.RangeError }
    if !FirstGlintTestVerify(a, &table, &cap, index) {
        fail vm.RangeError
    }
    verified := table.States().Verified(index) else { fail vm.RangeError }
    image := verified.Ref()
    fns: [0]runtime.NativeFn = []
    natives := try runtime.RegisterNatives(mut table, &fns)
    var out := List[u8].New(a)
    var embed_buf := List[u8].New(a)
    var jobs := runtime.JobQueue.New(a)
    var rem := halo.TrustedRemembered.New(a)
    defer rem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    var env := runtime.Env(s: mut *s, pk: h.pk, cycle: mut cycle, ss: &ss, agent: none, atoms: h.atoms, realm: mut r,
        names: names, call: FirstGlintFixtureNoCall, vs: mut vs, code: mut table, ray: none, tier: none,
        first_glint_budget: none, natives: natives, out: mut out, embed_buf: mut embed_buf, script: none, scratch: a, jobs: mut jobs,
        trusted_rem: mut rem, types: &types, after_collect: none, proxy: none, clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none, random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none, interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none)
    slot := env.code.AllocatedCount()
    var owner := try BindDiagnosticHeliosEnv(a, mut env, ActiveHeliosTestSeed, index, image)
    ck.That(CheckActiveHeliosFold(a, &owner, index, image, slot))
    registered := owner.ValidatePending() else err {
        _ = owner.Close(0)
        fail err
    }
    ck.That(registered)
    ck.That(owner.Close(0))
    ck.That(env.realm.ReadCodeDep(slot) == protector.DepInvalid && env.code.GetCodeObject(slot).IsNone())
    entry := env.code.GetFunction(index) else { fail vm.RangeError }
    ck.That(entry.Kind() == trusted.CodeKindRay)
}

CheckActiveHeliosFold(a: &Arena, owner: &ActiveHeliosRealmDep, index: u32, image: trusted.ImageRef, slot: u32): bool {
    masked := owner.Compile(a) else { return false }
    fold := masked.Fold()
    if fold.Reservation().Index() != slot || fold.FunctionIndex() != index || fold.Image().Addr() != image.Addr() {
        return false
    }
    base: u64 = 0x10_0000
    reach := masm_x64.Reach(chunk: base, chunk_len: 4096, far: false)
    placed := masked.Relocate(a, base, base - 0x1_0000, base + 0x1_0000, &reach) else { return false }
    storage := placed.Storage()
    body := fold.Native().body
    lo := bits.ReadU32LE(storage, body + 3) else { return false }
    hi := bits.ReadU32LE(storage, body + 10) else { return false }
    encrypted := bits.ReadU64LE(storage, body + 7 + int(Trunc[i32](lo))) else { return false }
    key := bits.ReadU64LE(storage, body + 14 + int(Trunc[i32](hi))) else { return false }
    var domain: [8]u8 = [76, 72, 70, 1, 0, 0, 0, 0]
    _ = bits.WriteU32LE(mut domain, 4, slot)
    value := word.BoxInt32(36)
    return key == hash.Sip13Bytes64(&domain, ActiveHeliosTestSeed) && (encrypted ^ key) == value &&
        placed.Bytes().Len() == fold.Native().Bytes().Len() && storage.Len() > placed.Bytes().Len() &&
        !masm.HasScriptConstant(storage, value, masm.Width.W64) && CheckHeliosSealedFold(a, &masked)
}

// An actual fresh write binds the blinded pool as well as the instructions, without publishing or entering Helios.
CheckHeliosSealedFold(a: &Arena, masked: &helios_x64.HeliosBlindedFoldArtifact): bool {
    if !IsJsJitSupported() {
        return true
    }
    space := vm.CodeSpace.NewFresh(1) else { return false }
    defer space.Release()
    var guard := space.Lock()
    (chunk, new_region: _) := guard.NewChunk() else {
        guard.Unlock()
        return false
    }
    guard.Unlock()
    lead := 16
    base := chunk.Base() + Trunc[u64](lead)
    reach := masm_x64.Reach(chunk: chunk.Base(), chunk_len: Trunc[u64](vm.CodeChunkBytes), far: false)
    relocated := masked.Relocate(a, base, chunk.RegionChunk().Base(), chunk.Base() + Trunc[u64](vm.CodePageBytes()), &reach) else { return false }
    storage := relocated.Storage()
    var bytes := a.Slice[u8](lead + storage.Len()) else { return false }
    (mut bytes[lead..]).CopyFrom(storage)
    if !RefusesHeliosSeal(&relocated, &space, chunk, bytes[..lead + relocated.Bytes().Len()], lead) {
        return false
    }
    last := bytes.Len() - 1
    bytes[last] ^= 1
    if !RefusesHeliosSeal(&relocated, &space, chunk, bytes[..], lead) {
        return false
    }
    bytes[last] ^= 1
    sealed := SealHeliosValidateFold(&relocated, &space, chunk, 0, bytes[..], lead) else { return false }
    checked := sealed.space.Lock()
    defer checked.Unlock()
    return sealed.write.MatchesExtent(chunk, base, base + Trunc[u64](storage.Len())) &&
        checked.OwnsFreshWrite(&sealed.write) && vm.CodeMapLookup(base).IsNone()
}

RefusesHeliosSeal(artifact: &helios_x64.HeliosRelocatedFold, space: &vm.CodeSpace, chunk: vm.Chunk, staging: []u8, lead: int): bool {
    _ = SealHeliosValidateFold(artifact, space, chunk, 0, staging, lead) else err {
        return match err {
            vm.RangeError { true }
            _ { false }
        }
    }
    return false
}

RefusesActiveHeliosDep(a: &Arena, context: mut cx.Cx, poke: trusted.AgentPoke,
    table: mut trusted.CodeTable, current: mut realm.Realm, seed: hash.Secret,
    function: u32, image: trusted.ImageRef): bool {
    owner := BindActiveHeliosRealmDep(a, context, poke, table, current, seed, function, image) else err {
        return match err {
            vm.RangeError { true }
            _ { false }
        }
    }
    _ = owner.Close(5)
    return false
}
