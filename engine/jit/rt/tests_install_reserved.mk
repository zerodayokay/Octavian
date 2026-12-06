// Why: PreparedGlintInstall needs tests verifying reserved index binding, concurrent reader safety, cancellation, and map-refusal rollback.
// What: Tests for PlacePreparedGlint, PreparedGlintInstall.Commit, and PreparedGlintInstall.Cancel.
// How: Uses barriers and reader tasks to assert no code-table or CodeMap publication occurs until commit succeeds and all resources release on cancel.

import layout
import oct_heap.trusted
import oct_platform.vm
import masm
import masm_x64
import std.atomic
import std.runtime
import std.sync

// A synthetic Glint frame prefix emitted through the same assembler forms as Frame.Prologue. It is never executed.
InstTestReservedObject(e: &masm_x64.Enc, index: u32, tables: []u64): InstallObject from e, tables {
    return InstallObject(kind: trusted.CodeKindGlintFn, code: e.Bytes(), relocs: e.Relocs(),
        record_tables: tables, code_index: index, lead_granules: 0)
}

InstTestEmitDescriptor(e: mut masm_x64.Enc, index: u32) {
    e.PushR(masm_x64.Gpr.Rbp)
    e.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rbp, masm_x64.Gpr.Rsp)
    desc := index | (layout.FrameKindGlint << layout.DescriptorKindShift)
    e.PushImm32(masm_x64.RelocKind.Imm32CodeObject, Trunc[i32](desc))
}

InstTestPreparedObject(e: mut masm_x64.Enc, r: &trusted.PreparedCodeObjectReservation): layout.CompileError!void {
    InstTestEmitDescriptor(e, r.Index())
    e.Ret()
    try e.Finish()
}

InstTestPreparedPlaceRefused(cc: mut ClusterCode, inst: &CodeInstaller, ct: &trusted.CodeTable,
    r: &trusted.PreparedCodeObjectReservation, f: u32, obj: InstallObject): bool {
    bad := cc.PlacePreparedGlint(inst, ct, r, f, obj) else err {
        return err.kind == layout.CompileErrorKind.Internal
    }
    bad.Cancel()
    return false
}

InstTestPublicationOrder(io: Io, start: &sync.Barrier, ct: &trusted.CodeTable, f: u32, p: InstallPlaced): bool {
    _ = start.Wait(io) else { return false }
    observed := InstTestPreparedReads(ct, f, p)
    _ = start.Wait(io) else { return false }
    final := ct.GetFunction(f) else { return false }
    return observed && final.Kind() == trusted.CodeKindFnGlint && final.EntryAddr() == p.start &&
        final.CodeIndex() == p.code_index && vm.CodeMapLookup(p.start).IsSome()
}

InstTestPreparedReads(ct: &trusted.CodeTable, f: u32, p: InstallPlaced): bool {
    for _ in 0..50_000 {
        function := ct.GetFunction(f) else { return false }
        mapped := vm.CodeMapLookup(p.start)
        if range := mapped {
            object := ct.GetCodeObject(p.code_index) else { return false }
            if range.code_index != p.code_index || range.start != p.start || object.EntryAddr() != p.start {
                return false
            }
        }
        if function.Kind() == trusted.CodeKindFnGlint {
            return mapped.IsSome() && function.CodeIndex() == p.code_index && function.EntryAddr() == p.start
        }
        if function.Kind() != trusted.CodeKindRay {
            return false
        }
    }
    return true
}

InstTestRejectPreparedSnapshot(p: &PreparedGlintInstall, item: vm.CodeRange): bool {
    w := p.placement.Lock() else { return false }
    defer w.Unlock()
    map := p.installer.map.Lock()
    defer map.Unlock()
    var g := p.installer.Space().Lock()
    defer g.Unlock()
    items := [item]
    snap := vm.CodeMapSnapshot.Of(items[..]) else { return false }
    w.CommitFresh(mut g, &snap) else err {
        return match err {
            vm.RangeError { true }
            _ { false }
        }
    }
    return false
}

InstTestReadPrepared(io: Io, start: &sync.Barrier, ct: &trusted.CodeTable, f: u32, p: InstallPlaced, passed: &atomic.Atomic[u8]) {
    if InstTestPublicationOrder(io, start, ct, f, p) {
        // release; pairs with the fixture's acquire when it checks the reader's result.
        passed.Store(1, atomic.Release)
    }
}

InstTestPreparedReader(io: Io, start: &sync.Barrier, ct: &trusted.CodeTable, f: u32, p: InstallPlaced, passed: &atomic.Atomic[u8]) {
    scope s := io.Scope() {
        s.go InstTestReadPrepared(io, start, ct, f, p, passed)
    }
}

test "CT8.8 prepared Glint composes the exact table, fresh placement and snapshot without entering code" (sys: &System) {
    a := sys.heap.Alloc()
    inst := CodeInstaller.NewFresh(a, 1).Must()
    defer inst.Release()
    var cc := ClusterCode.New(a, InstTestCluster).Must()
    defer cc.Release()
    var ct := trusted.CodeTable.NewPrepared(16, 4).Must()
    defer ct.Release()
    var other := trusted.CodeTable.NewPrepared(16, 4).Must()
    defer other.Release()
    f := ct.AllocRayFunction(2, 17).Must()
    spare := ct.AllocRayFunction(3, 29).Must()
    _ = other.AllocRayFunction(2, 17).Must()
    _ = other.AllocRayFunction(3, 29).Must()
    r := ct.ReservePreparedCodeObject(trusted.CodeKindGlintFn).Must()
    foreign := other.ReservePreparedCodeObject(trusted.CodeKindGlintFn).Must()
    Assert(r.Index() == foreign.Index())
    var e := masm_x64.Enc.New(sys.arena)
    InstTestPreparedObject(mut e, &r).Must()
    tables: [0]u64 = []
    var obj := InstTestReservedObject(&e, r.Index(), tables[..])
    obj.lead_granules = 1
    Assert(InstTestPreparedPlaceRefused(mut cc, &inst, &ct, &foreign, f, obj))
    alias := f + ct.CommittedLen()
    Assert(InstTestPreparedPlaceRefused(mut cc, &inst, &ct, &r, alias, obj))
    var copies := ClusterCode.New(a, InstTestCluster + 1).Must()
    defer copies.Release()
    offsets := [u32(0)]
    copies.SetSharedStubs(SharedStubsImage(code: obj.code, relocs: obj.relocs, stubs: offsets[..])).Must()
    Assert(InstTestPreparedPlaceRefused(mut copies, &inst, &ct, &r, f, obj))
    Assert(vm.CodeRegionCount() == 0 && other.CancelPreparedCodeObjectReservation(&foreign))

    first := cc.PlacePreparedGlint(&inst, &ct, &r, f, obj).Must()
    var duplicate := ClusterCode.New(a, InstTestCluster).Must()
    defer duplicate.Release()
    second := duplicate.PlacePreparedGlint(&inst, &ct, &r, spare, obj).Must()
    duplicate_pc := second.Placed().start
    placed := first.Placed()
    Assert(placed.code_index == r.Index() && placed.start != 0 && placed.length == Trunc[u32](obj.code.Len()))
    before := ct.GetFunction(f).Must()
    Assert(before.Kind() == trusted.CodeKindRay && before.EntryAddr() == 0)
    Assert(vm.CodeMapLookup(placed.start).IsNone() && ct.GetCodeObject(r.Index()).IsNone())
    bad := vm.CodeRange(start: placed.start - 1, end: placed.start + u64(placed.length), code_index: r.Index(), cluster_id: InstTestCluster)
    Assert(InstTestRejectPreparedSnapshot(&first, bad))
    var relabeled := bad
    relabeled.start = placed.start
    relabeled.end += 1
    Assert(InstTestRejectPreparedSnapshot(&first, relabeled))
    relabeled.end -= 1
    relabeled.cluster_id += 1
    Assert(InstTestRejectPreparedSnapshot(&first, relabeled))
    Assert(vm.CodeMapLookup(placed.start).IsNone() && ct.GetCodeObject(r.Index()).IsNone() && ct.GetFunction(f).Must().Kind() == trusted.CodeKindRay)
    start := sync.Barrier.New(2)
    passed := atomic.Atomic[u8].New(0)
    scope s := sys.io.Scope() {
        s.go InstTestPreparedReader(runtime.Dedicated(sys.io), &start, &ct, f, placed, &passed)
        _ = start.Wait(sys.io).Must()
        committed := first.Commit()
        _ = start.Wait(sys.io).Must()
        Assert(committed.IsNone())
    }
    Assert(passed.Load(atomic.Acquire) == 1)
    Assert(second.Commit().Must() == layout.CompileErrorKind.Internal)
    Assert(duplicate_pc != placed.start && vm.CodeMapLookup(duplicate_pc).IsNone() && duplicate.Records().Len() == 0)
    Assert(ct.GetFunction(spare).Must().Kind() == trusted.CodeKindRay)
    target := ct.GetFunction(f).Must()
    Assert(target.Kind() == trusted.CodeKindFnGlint && target.CodeIndex() == r.Index() && target.EntryAddr() == placed.start)
    Assert(target.Arity() == before.Arity() && target.Regs() == before.Regs())
    Assert(ct.GetCodeObject(target.CodeIndex()).Must().EntryAddr() == placed.start)
    saved := vm.CodeMapLookup(placed.start).Must()
    Assert(saved.start == placed.start && saved.end == placed.start +% u64(placed.length))
    Assert(saved.code_index == r.Index() && saved.cluster_id == InstTestCluster)
    Assert(vm.CodeMapLookup(saved.end -% 1).Must().code_index == r.Index() && vm.CodeMapLookup(saved.end).IsNone())
    record := cc.Records()[0]
    Assert(record.code_index == r.Index() && record.chunk.Base() +% u64(record.offset) == saved.start)
    Assert(record.length == placed.length && !ct.CancelPreparedCodeObjectReservation(&r))
    if vm.QuerySupported() {
        var g := inst.Space().Lock()
        Assert(g.CodeViewsSealed(record.chunk, Cast[int](record.offset), Cast[int](record.length)).Must())
        g.Unlock()
    }

    canceled := ct.ReservePreparedCodeObject(trusted.CodeKindGlintFn).Must()
    var ce := masm_x64.Enc.New(sys.arena)
    InstTestPreparedObject(mut ce, &canceled).Must()
    cobj := InstTestReservedObject(&ce, canceled.Index(), tables[..])
    pending := cc.PlacePreparedGlint(&inst, &ct, &canceled, spare, cobj).Must()
    gap := pending.Placed().start
    pending.Cancel()
    Assert(gap == placed.start - Trunc[u64](InstGranuleBytes) + vm.PageBytes && vm.CodeMapLookup(gap).IsNone())
    Assert(!ct.CancelPreparedCodeObjectReservation(&canceled) && ct.GetCodeObject(canceled.Index()).IsNone())
    Assert(cc.Records().Len() == 1 && cc.Placed()[0].failed.IsSome())

    refused := ct.ReservePreparedCodeObject(trusted.CodeKindGlintFn).Must()
    var re := masm_x64.Enc.New(sys.arena)
    InstTestPreparedObject(mut re, &refused).Must()
    robj := InstTestReservedObject(&re, refused.Index(), tables[..])
    last := cc.PlacePreparedGlint(&inst, &ct, &refused, spare, robj).Must()
    next := last.Placed().start
    Assert(next == gap + vm.PageBytes)
    var g := inst.Space().Lock()
    _ = g.TestRefuseWriteOpen(31)
    g.Unlock()
    Assert(last.Commit().Must() == layout.CompileErrorKind.Internal)
    Assert(ct.GetFunction(spare).Must().Kind() == trusted.CodeKindRay && ct.GetFunction(f).Must().EntryAddr() == saved.start)
    Assert(!ct.CancelPreparedCodeObjectReservation(&refused) && ct.GetCodeObject(refused.Index()).IsNone())
    Assert(cc.Records().Len() == 1 && cc.Placed()[0].failed.IsSome())
    Assert(vm.CodeMapLookup(saved.start).Must().code_index == r.Index() && vm.CodeMapLookup(next).IsNone())
    var map := inst.map.Lock()
    Assert(map.Mut().All().Len() == 1)
    map.Unlock()
}

test "CT8.8 prepared Glint external cancellation and region-init hold both refuse without publication" (sys: &System) {
    a := sys.heap.Alloc()
    inst := CodeInstaller.NewFresh(a, 1).Must()
    defer inst.Release()
    var cc := ClusterCode.New(a, InstTestCluster).Must()
    defer cc.Release()
    var ct := trusted.CodeTable.NewPrepared(16, 4).Must()
    defer ct.Release()
    f := ct.AllocRayFunction(2, 17).Must()
    tables: [0]u64 = []
    for attempt in 0..2 {
        r := ct.ReservePreparedCodeObject(trusted.CodeKindGlintFn).Must()
        var e := masm_x64.Enc.New(sys.arena)
        InstTestPreparedObject(mut e, &r).Must()
        obj := InstTestReservedObject(&e, r.Index(), tables[..])
        p := cc.PlacePreparedGlint(&inst, &ct, &r, f, obj).Must()
        pc := p.Placed().start
        if attempt == 0 {
            Assert(ct.CancelPreparedCodeObjectReservation(&r))
        } else {
            var g := inst.Space().Lock()
            g.HoldAfterRegionInitFailure()
            g.Unlock()
        }
        Assert(p.Commit().Must() == layout.CompileErrorKind.Internal)
        Assert(ct.GetFunction(f).Must().Kind() == trusted.CodeKindRay && ct.GetCodeObject(r.Index()).IsNone())
        Assert(vm.CodeMapLookup(pc).IsNone() && cc.Records().Len() == 0 && cc.Placed()[0].failed.IsSome())
        Assert(!ct.CancelPreparedCodeObjectReservation(&r))
    }
}

test "CT8.8 stages first Glint with its reserved descriptor, rejects aliases and preserves startup entries" (sys: &System) {
    a := sys.heap.Alloc()
    var inst := CodeInstaller.New(a, 1).Must()
    defer inst.Release()
    var cc := ClusterCode.New(a, InstTestCluster).Must()
    defer cc.Release()
    var ct := trusted.CodeTable.New(8, 2).Must()
    defer ct.Release()
    var other := trusted.CodeTable.New(8, 2).Must()
    defer other.Release()
    ray := ct.AllocRayFunction(2, 3).Must()
    native := ct.AllocNativeFunction().Must()
    _ = other.AllocRayFunction(2, 3).Must()
    _ = other.AllocNativeFunction().Must()
    r := ct.ReserveCodeObject(trusted.CodeKindGlintFn).Must()
    foreign := other.ReserveCodeObject(trusted.CodeKindGlintFn).Must()
    i := r.Index()
    Assert(foreign.Index() == i)
    var frame := masm.Glint.New(sys.arena)
    frame.Prologue(i, masm.GlintFrameSize(0))
    frame.Tail()
    frame.Finish().Must()
    Assert(InstGlintIndexMatches(frame.Bytes(), frame.Relocs(), i))

    var e := masm_x64.Enc.New(sys.arena)
    InstTestEmitDescriptor(mut e, i)
    e.Ret()
    e.Finish().Must()
    tables: [0]u64 = []
    o := InstTestReservedObject(&e, i, tables[..])
    var numeric_alias := o
    numeric_alias.code_index = i + ct.CommittedLen()
    var wrong_reloc := o
    relocs := [masm_x64.Reloc(kind: masm_x64.RelocKind.Imm32CodeObject, at: 5, arg: i + 1, aux: 0)]
    wrong_reloc.relocs = relocs[..]
    var recompiled := masm_x64.Enc.New(sys.arena)
    InstTestEmitDescriptor(mut recompiled, i + 1)
    recompiled.Ret()
    recompiled.Finish().Must()
    wrong_bytes := InstTestReservedObject(&recompiled, i, tables[..])
    objs := [o, numeric_alias, wrong_reloc, wrong_bytes, o, o]
    rs := [foreign, r, r, r, r, r]
    Assert(InstTestKind(cc.PlaceReserved(&inst, &ct, objs[..], rs[0..1])) == layout.CompileErrorKind.Internal)
    cc.Place(&inst, &ct, objs[0..1]).Must()
    Assert(cc.Placed()[0].failed.IsSome() && vm.CodeRegionCount() == 0)
    cc.Commit(&inst, mut ct).Must()

    var overlap := o
    overlap_sites := [o.relocs[0], masm_x64.Reloc(kind: masm_x64.RelocKind.Imm32Function, at: 5, arg: 0, aux: 0)]
    overlap.relocs = overlap_sites[..]
    var duplicate := o
    duplicate_sites := [o.relocs[0], o.relocs[0]]
    duplicate.relocs = duplicate_sites[..]
    var with_aux := o
    aux_sites := [masm_x64.Reloc(kind: masm_x64.RelocKind.Imm32CodeObject, at: 5, arg: i, aux: 1)]
    with_aux.relocs = aux_sites[..]
    malformed := [overlap, duplicate, with_aux]
    cc.PlaceReserved(&inst, &ct, malformed[..], rs[3..6]).Must()
    for p in cc.Placed() {
        Assert(p.failed.IsSome() && p.start == 0 && p.code_index == InstallNoIndex)
    }
    Assert(vm.CodeRegionCount() == 0)
    cc.Commit(&inst, mut ct).Must()
    Assert(ct.HasCodeObjectReservation(r, trusted.CodeKindGlintFn))

    // A later relocation must preserve the verified index after the descriptor.
    var e_with_site := masm_x64.Enc.New(sys.arena)
    InstTestEmitDescriptor(mut e_with_site, i)
    e_with_site.PushImm32(masm_x64.RelocKind.Imm32CodeObject, Trunc[i32](i))
    e_with_site.Finish().Must()
    var changed := InstTestReservedObject(&e_with_site, i, tables[..])
    sites := [changed.relocs[0], changed.relocs[1],
        masm_x64.Reloc(kind: masm_x64.RelocKind.Imm32Function, at: changed.relocs[1].at, arg: i + 1, aux: 0)]
    changed.relocs = sites[..]
    changed_objs := [changed]
    cc.PlaceReserved(&inst, &ct, changed_objs[..], rs[4..5]).Must()
    Assert(cc.Placed()[0].failed.IsSome() && cc.Placed()[0].start == 0)
    cc.Commit(&inst, mut ct).Must()
    Assert(ct.HasCodeObjectReservation(r, trusted.CodeKindGlintFn))

    cc.PlaceReserved(&inst, &ct, objs[4..5], rs[4..5]).Must()
    before := cc.Placed()[0].start
    Assert(before != 0)
    Assert(InstTestKind(cc.Commit(&inst, mut other)) == layout.CompileErrorKind.Internal)
    Assert(ct.HasCodeObjectReservation(r, trusted.CodeKindGlintFn) &&
        other.HasCodeObjectReservation(foreign, trusted.CodeKindGlintFn) && vm.CodeMapLookup(before).IsNone())

    cc.PlaceReserved(&inst, &ct, objs[..], rs[..]).Must()
    p := cc.Placed()[4]
    Assert(p.failed.IsNone() && p.code_index == i && p.start != 0)
    for k in [0, 1, 2, 3, 5] {
        Assert(cc.Placed()[k].failed.IsSome() && cc.Placed()[k].start == 0 && cc.Placed()[k].code_index == InstallNoIndex)
    }
    Assert(ct.GetCodeObject(i).IsNone() && vm.CodeMapLookup(p.start).IsNone() && cc.Records().Len() == 0)
    Assert(InstTestKind(InstallFunctionEntry(mut ct, ray, trusted.CodeKindFnGlint, i)) == layout.CompileErrorKind.Internal)
    cc.Commit(&inst, mut ct).Must()
    Assert(ct.GetCodeObject(i).Must().EntryAddr() == p.start && cc.Records()[0].code_index == i)
    Assert(vm.CodeMapLookup(p.start).Must().code_index == i)
    Assert(InstTestLeAt(p.start + 5, 4) == u64(i | (layout.FrameKindGlint << layout.DescriptorKindShift)))
    f := ct.GetFunction(ray).Must()
    Assert(f.Kind() == trusted.CodeKindRay && f.EntryAddr() == 0 && f.Arity() == 2 && f.Regs() == 3)
    Assert(ct.GetFunction(native).Must().Kind() == trusted.CodeKindNative && ct.GetFunction(native).Must().EntryAddr() == 0)
    cc.PlaceReserved(&inst, &ct, objs[4..5], rs[4..5]).Must()
    Assert(cc.Placed()[0].failed.IsSome())
    cc.Commit(&inst, mut ct).Must()
    Assert(cc.Records().Len() == 1 && ct.GetCodeObject(i).Must().EntryAddr() == p.start)
}

test "CT8.8 cancellation after placement prevents all entry writes and returns the granules" (sys: &System) {
    a := sys.heap.Alloc()
    inst := CodeInstaller.New(a, 1).Must()
    defer inst.Release()
    var cc := ClusterCode.New(a, InstTestCluster).Must()
    defer cc.Release()
    var ct := trusted.CodeTable.New(8, 2).Must()
    defer ct.Release()
    first := ct.ReserveCodeObject(trusted.CodeKindGlintFn).Must()
    second := ct.ReserveCodeObject(trusted.CodeKindGlintFn).Must()
    var e1 := masm_x64.Enc.New(sys.arena)
    InstTestEmitDescriptor(mut e1, first.Index())
    e1.Finish().Must()
    var e2 := masm_x64.Enc.New(sys.arena)
    InstTestEmitDescriptor(mut e2, second.Index())
    e2.Finish().Must()
    tables: [0]u64 = []
    objs := [InstTestReservedObject(&e1, first.Index(), tables[..]), InstTestReservedObject(&e2, second.Index(), tables[..])]
    rs := [first, second]
    cc.PlaceReserved(&inst, &ct, objs[..], rs[..]).Must()
    start := cc.Placed()[0].start
    end := cc.Placed()[1].start
    Assert(start != 0 && end > start && ct.CancelCodeObjectReservation(second))
    Assert(InstTestKind(cc.Commit(&inst, mut ct)) == layout.CompileErrorKind.Internal)
    Assert(ct.HasCodeObjectReservation(first, trusted.CodeKindGlintFn))
    Assert(!ct.HasCodeObjectReservation(second, trusted.CodeKindGlintFn))
    Assert(ct.GetCodeObject(first.Index()).IsNone() && ct.GetCodeObject(second.Index()).IsNone())
    Assert(cc.Records().Len() == 0 && vm.CodeMapLookup(start).IsNone() && vm.CodeMapLookup(end).IsNone())
    cc.PlaceReserved(&inst, &ct, objs[..], rs[..]).Must()
    Assert(cc.Placed()[0].start == start && cc.Placed()[1].failed.IsSome())
    cc.Commit(&inst, mut ct).Must()
    Assert(ct.GetCodeObject(first.Index()).Must().EntryAddr() == start && vm.CodeMapLookup(start).Must().code_index == first.Index())
}

test "CT8.8 checked map refusal discards written indices and preserves the prior map" (sys: &System) {
    a := sys.heap.Alloc()
    inst := CodeInstaller.New(a, 1).Must()
    defer inst.Release()
    var cc := ClusterCode.New(a, InstTestCluster).Must()
    defer cc.Release()
    var ct := trusted.CodeTable.New(8, 2).Must()
    defer ct.Release()
    first := ct.ReserveCodeObject(trusted.CodeKindGlintFn).Must()
    second := ct.ReserveCodeObject(trusted.CodeKindGlintFn).Must()
    var e1 := masm_x64.Enc.New(sys.arena)
    InstTestEmitDescriptor(mut e1, first.Index())
    e1.Finish().Must()
    var e2 := masm_x64.Enc.New(sys.arena)
    InstTestEmitDescriptor(mut e2, second.Index())
    e2.Finish().Must()
    tables: [0]u64 = []
    objs := [InstTestReservedObject(&e1, first.Index(), tables[..]), InstTestReservedObject(&e2, second.Index(), tables[..])]
    rs := [first, second]
    cc.PlaceReserved(&inst, &ct, objs[..], rs[..]).Must()
    start := cc.Placed()[0].start
    conflict := cc.Placed()[1].start
    Assert(start != 0 && conflict > start)
    Assert(ct.GetCodeObject(first.Index()).IsNone() && ct.GetCodeObject(second.Index()).IsNone())
    // Force the checked snapshot to reject an overlap after the batch has staged both entries and records.
    conflicting := [vm.CodeRange(start: conflict, end: conflict + 1, code_index: 2, cluster_id: InstTestCluster)]
    inst.PublishRanges(conflicting[..]).Must()
    Assert(InstTestKind(cc.Commit(&inst, mut ct)) == layout.CompileErrorKind.Internal)
    for r in rs {
        Assert(!ct.HasCodeObjectReservation(r, trusted.CodeKindGlintFn) && ct.GetCodeObject(r.Index()).IsNone())
        Assert(!ct.CancelCodeObjectReservation(r))
    }
    for p in cc.Placed() {
        Assert(p.failed.IsSome() && p.start == 0 && p.code_index == InstallNoIndex)
    }
    Assert(cc.Records().Len() == 0 && vm.CodeMapLookup(start).IsNone())
    Assert(vm.CodeMapLookup(conflict).Must().code_index == 2 && vm.CodeMapLookup(conflict + 1).IsNone())

    fresh := ct.ReserveCodeObject(trusted.CodeKindGlintFn).Must()
    Assert(fresh.Index() > second.Index())
    var e3 := masm_x64.Enc.New(sys.arena)
    InstTestEmitDescriptor(mut e3, fresh.Index())
    e3.Finish().Must()
    retry := [InstTestReservedObject(&e3, fresh.Index(), tables[..])]
    retry_rs := [fresh]
    cc.PlaceReserved(&inst, &ct, retry[..], retry_rs[..]).Must()
    Assert(cc.Placed()[0].start == start)
    cc.Commit(&inst, mut ct).Must()
    Assert(vm.CodeMapLookup(start).Must().code_index == fresh.Index() && vm.CodeMapLookup(conflict).Must().code_index == 2)
}
