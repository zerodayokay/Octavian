// Why: prepared 16-byte CodeTable slots must remain tear-free under concurrent tier selection and enforce strict reservation and format checks.
// What: unit tests covering PreparedCodeSlot layout, prepared adapter patching, exact published-object selection, legacy/foreign rejection, prefix growth, and concurrent reader/writer races.
// How: runs multi-carrier tier-update races asserting readers always observe a consistent (kind, payload) tuple.

import oct_platform.vm
import std.atomic
import std.runtime
import std.sync

test "CT8.8 prepared slots keep the exact 16-byte dispatch layout" {
    Assert(SizeOf[PreparedCodeSlot]() == CodeTableEntrySize && CodeTableEntrySize == 16)
    Assert(AlignOf[PreparedCodeSlot]() == 8)
    Assert(OffCodeSelector == 0 && OffCodeArity == 4 && OffCodeRegs == 6 && OffCodePayload == 8)
    Assert(SizeOf[atomic.Atomic[u32]]() == 4 && AlignOf[atomic.Atomic[u32]]() == 4)
    Assert(SizeOf[atomic.Atomic[u16]]() == 2 && AlignOf[atomic.Atomic[u16]]() == 2)
    Assert(SizeOf[atomic.Atomic[u64]]() == 8 && AlignOf[atomic.Atomic[u64]]() == 8)
    selector := CodeSelector(CodeKindFnGlint, CodeIndexMask)
    Assert(SelectorKind(selector) == CodeKindFnGlint && selector >> 4 == CodeIndexMask)
    Assert((selector & CodeAdapterReady) != 0)
}

PublishTestPreparedObject(ct: &CodeTable, r: &PreparedCodeObjectReservation, addr: u64): bool {
    var w := ct.LockPreparedWriter()
    defer w.Unlock()
    return w.PublishCodeObject(r, addr)
}

SelectTestPreparedTier(ct: &CodeTable, fn_index: u32, kind: u8, index: u32): bool {
    var w := ct.LockPreparedWriter()
    defer w.Unlock()
    return w.SelectTier(fn_index, kind, index)
}

PatchTestPreparedAdapters(ct: &CodeTable, ray: u64, native: u64): u32 {
    var w := ct.LockPreparedWriter()
    defer w.Unlock()
    return w.PatchAdapters(ray, native)
}

test "CT8.8 prepared adapters keep A and R and show zero until ready" {
    var ct := try CodeTable.NewPrepared(16, 2)
    defer ct.Release()
    ray := try ct.AllocRayFunction(5, 17)
    native := try ct.AllocNativeFunction()
    pending := (try ct.ReservePreparedCodeObject(CodeKindGlintFn)).Index()
    Assert(ct.GetRaw(pending).IsFree())
    Assert(ct.PatchAdapters(0x1010, 0x2020) == 0)
    ray_slot := ct.PreparedSlot(ray)
    // Pause publication after the payload store to exercise the unready read.
    ray_slot.payload.Store(0x1010, atomic.Relaxed)
    old := ct.GetFunction(ray).Must()
    Assert(old.Kind() == CodeKindRay && old.CodeIndex() == 0 && old.EntryAddr() == 0)
    Assert(old.Arity() == 5 && old.Regs() == 17)
    Assert(ct.GetFunction(native).Must().EntryAddr() == 0)

    Assert(PatchTestPreparedAdapters(&ct, 0, 0x2020) == 0)
    Assert(PatchTestPreparedAdapters(&ct, 0x1010, 0x2020) == 2)
    Assert(PatchTestPreparedAdapters(&ct, 0xABCD, 0xBEEF) == 0)
    ray_later := try ct.AllocRayFunction(5, 17)
    native_later := try ct.AllocFunction(CodeKindNative, 0, 0, 0, 0)
    for i in [ray, ray_later] {
        entry := ct.GetByKind(i, CodeKindRay).Must()
        Assert(entry.Arity() == 5 && entry.Regs() == 17)
        Assert(entry.EntryAddr() == 0x1010 && entry.CodeIndex() == 0)
    }
    for i in [native, native_later] {
        entry := ct.GetByKind(i, CodeKindNative).Must()
        Assert(entry.EntryAddr() == 0x2020 && entry.CodeIndex() == 0)
    }
    Assert(ct.GetRaw(pending).IsFree())
}

test "CT8.8 prepared entries require the exact published object of the selected tier" {
    var ct := try CodeTable.NewPrepared(32, 4)
    defer ct.Release()
    ray := try ct.AllocRayFunction(19, 43)
    native := try ct.AllocNativeFunction()
    obj := try ct.ReservePreparedCodeObject(CodeKindGlintFn)
    canceled := try ct.ReservePreparedCodeObject(CodeKindGlintFn)
    index := obj.Index()
    alias := index + ct.CommittedLen()
    Assert(ct.GetRaw(index).kind_word == 0 && ct.GetRaw(index).EntryAddr() == 0 && ct.GetCodeObject(index).IsNone())
    Assert(!SelectTestPreparedTier(&ct, ray, CodeKindFnGlint, index))
    Assert(ct.CancelPreparedCodeObjectReservation(&canceled))
    Assert(ct.GetRaw(canceled.Index()).kind_word == 0 && ct.GetRaw(canceled.Index()).EntryAddr() == 0 && ct.GetCodeObject(canceled.Index()).IsNone())
    Assert(!PublishTestPreparedObject(&ct, &canceled, 0x3030))
    Assert(!SelectTestPreparedTier(&ct, ray, CodeKindFnGlint, canceled.Index()))
    Assert(!PublishTestPreparedObject(&ct, &obj, 0))
    Assert(PublishTestPreparedObject(&ct, &obj, 0x3030))
    Assert(!PublishTestPreparedObject(&ct, &obj, 0x4040))
    Assert(!ct.CancelPreparedCodeObjectReservation(&obj))
    Assert(!SelectTestPreparedTier(&ct, ray, CodeKindFnHeliosO1, index))
    Assert(!SelectTestPreparedTier(&ct, native, CodeKindFnGlint, index))
    Assert(!SelectTestPreparedTier(&ct, alias, CodeKindFnGlint, index))
    Assert(!SelectTestPreparedTier(&ct, ray, CodeKindFnGlint, alias))
    slot := ct.PreparedSlot(index)
    Assert(slot.ObjectEntry(CodeSelector(CodeKindGlintFn, index +% 1), index).IsNone())
    Assert(ct.GetCodeObject(alias).IsNone() && ct.GetByKind(alias, CodeKindGlintFn).IsNone())
    Assert(ct.GetFunction(ray).Must().Kind() == CodeKindRay)

    Assert(SelectTestPreparedTier(&ct, ray, CodeKindFnGlint, index))
    entry := ct.GetFunction(ray).Must()
    Assert(entry.Arity() == 19 && entry.Regs() == 43)
    Assert(entry.Kind() == CodeKindFnGlint && entry.CodeIndex() == index && entry.EntryAddr() == 0x3030)
    Assert(ct.GetFunction(index).IsNone() && ct.GetCodeObject(ray).IsNone())
    Assert(!ct.FreeEntry(index) && !ct.FreeEntry(ray))
    Assert(!ct.UpdateFunctionTier(ray, CodeKindRay, 0, 0))
    Assert(ct.GetFunction(ray).Must().EntryAddr() == 0x3030)
}

test "CT8.8 prepared writers reject reservations from other tables and the legacy format" {
    var ct := try CodeTable.NewPrepared(2, 2)
    defer ct.Release()
    other := try CodeTable.NewPrepared(2, 2)
    defer other.Release()
    index := (try ct.ReservePreparedCodeObject(CodeKindGlintFn)).Index()
    foreign := try other.ReservePreparedCodeObject(CodeKindGlintFn)
    Assert(index == foreign.Index())
    Assert(!ct.CancelPreparedCodeObjectReservation(&foreign))
    Assert(!PublishTestPreparedObject(&ct, &foreign, 0x3030))
    Assert(ct.GetCodeObject(index).IsNone())
    Assert(PublishTestPreparedObject(&other, &foreign, 0x3030))

    // Even the old token's matching raw address and index give it no authority over prepared slots.
    legacy := CodeObjectReservation(owner: ct.table.EntryAddr(0), index: index, kind: CodeKindGlintFn)
    Assert(!ct.HasCodeObjectReservation(legacy, CodeKindGlintFn))
    Assert(!ct.CancelCodeObjectReservation(legacy) && !ct.PublishReservedCodeObject(legacy, 0x3030))
    var refused_object := false
    _ = ct.AllocCodeObject(CodeKindGlintFn, 0x3030) else { refused_object = true }
    Assert(refused_object)
    var refused_function := false
    _ = ct.AllocFunction(CodeKindFnGlint, 0x3030, index, 0, 0) else { refused_function = true }
    Assert(refused_function)
    var refused_native := false
    _ = ct.AllocFunction(CodeKindNative, 0, 0, 1, 0) else { refused_native = true }
    Assert(refused_native)
    _ = ct.ReserveCodeObject(CodeKindGlintFn) else {
        Assert(ct.AllocatedCount() == 1)
        return
    }
    Assert(false)
}

test "CT8.8 prepared growth publishes a zeroed prefix without changing old slots" {
    slots_per_page := Trunc[u32](vm.PageBytes) / Trunc[u32](CodeTableEntrySize)
    var ct := try CodeTable.NewPrepared(slots_per_page * 2, slots_per_page)
    defer ct.Release()
    ray := try ct.AllocRayFunction(5, 17)
    for _ in 1..slots_per_page {
        _ = try ct.ReservePreparedCodeObject(CodeKindGlintFn)
    }
    Assert(ct.CommittedLen() == slots_per_page)
    Assert(ct.GetCodeObject(slots_per_page).IsNone())
    reservation := try ct.ReservePreparedCodeObject(CodeKindGlintFn)
    Assert(reservation.Index() == slots_per_page && ct.CommittedLen() == slots_per_page * 2)
    Assert(ct.GetRaw(slots_per_page + 1).IsFree())
    Assert(PublishTestPreparedObject(&ct, &reservation, 0x3030))
    Assert(ct.GetCodeObject(slots_per_page).Must().EntryAddr() == 0x3030)
    entry := ct.GetFunction(ray).Must()
    Assert(entry.Kind() == CodeKindRay && entry.Arity() == 5 && entry.Regs() == 17 && entry.EntryAddr() == 0)
}

struct CodeTierRace {
    function: u32
    old_index: u32
    new_index: u32
    start: sync.Barrier
    finish: sync.Barrier
    failed: atomic.Atomic[u8]
}

ReadCodeTierRace(io: Io, ct: &CodeTable, race: &CodeTierRace) {
    old_call := ct.GetFunction(race.function) else { FreeCodeEntry }
    _ = race.start.Wait(io) else {
        race.failed.Store(1, atomic.Relaxed)
        return
    }
    for _ in 0..100_000 {
        entry := ct.GetFunction(race.function) else { FreeCodeEntry }
        old := entry.Kind() == CodeKindFnGlint && entry.CodeIndex() == race.old_index && entry.EntryAddr() == 0x1111
        new := entry.Kind() == CodeKindFnHeliosO1 && entry.CodeIndex() == race.new_index && entry.EntryAddr() == 0x2222
        if (!old && !new) || entry.Arity() != 3 || entry.Regs() != 71 {
            race.failed.Store(1, atomic.Relaxed)
        }
    }
    _ = race.finish.Wait(io) else {
        race.failed.Store(1, atomic.Relaxed)
        return
    }
    next_call := ct.GetFunction(race.function) else { FreeCodeEntry }
    if old_call.Kind() != CodeKindFnGlint || old_call.CodeIndex() != race.old_index || old_call.EntryAddr() != 0x1111 ||
        next_call.Kind() != CodeKindFnHeliosO1 || next_call.CodeIndex() != race.new_index || next_call.EntryAddr() != 0x2222 {
        race.failed.Store(1, atomic.Relaxed)
    }
}

WriteCodeTierRace(io: Io, ct: &CodeTable, race: &CodeTierRace, new: &PreparedCodeObjectReservation) {
    _ = race.start.Wait(io) else {
        race.failed.Store(1, atomic.Relaxed)
        return
    }
    if !PublishTestPreparedObject(ct, new, 0x2222) {
        race.failed.Store(1, atomic.Relaxed)
    }
    for _ in 0..10_000 {
        if !SelectTestPreparedTier(ct, race.function, CodeKindFnGlint, race.old_index) ||
            !SelectTestPreparedTier(ct, race.function, CodeKindFnHeliosO1, race.new_index) {
            race.failed.Store(1, atomic.Relaxed)
            break
        }
    }
    _ = race.finish.Wait(io) else {
        race.failed.Store(1, atomic.Relaxed)
        return
    }
}

CodeTierRaceReader(io: Io, ct: &CodeTable, race: &CodeTierRace) {
    scope s := io.Scope() {
        s.go ReadCodeTierRace(io, ct, race)
    }
}

test "CT8.8 prepared dispatch returns the old or new tuple under concurrent selection" (sys: &System) {
    var ct := try CodeTable.NewPrepared(32, 4)
    defer ct.Release()
    f := try ct.AllocRayFunction(3, 71)
    old := try ct.ReservePreparedCodeObject(CodeKindGlintFn)
    new := try ct.ReservePreparedCodeObject(CodeKindHeliosFn)
    Assert(PublishTestPreparedObject(&ct, &old, 0x1111))
    Assert(SelectTestPreparedTier(&ct, f, CodeKindFnGlint, old.Index()))
    old_call := ct.GetFunction(f).Must()
    race := CodeTierRace(
        function: f,
        old_index: old.Index(),
        new_index: new.Index(),
        start: sync.Barrier.New(2),
        finish: sync.Barrier.New(2),
        failed: atomic.Atomic[u8].New(0),
    )
    scope s := sys.io.Scope() {
        s.go CodeTierRaceReader(runtime.Dedicated(sys.io), &ct, &race)
        s.go WriteCodeTierRace(sys.io, &ct, &race, &new)
    }
    Assert(race.failed.Load(atomic.Acquire) == 0)
    next_call := ct.GetFunction(f).Must()
    Assert(next_call.Kind() == CodeKindFnHeliosO1 && next_call.CodeIndex() == new.Index() && next_call.EntryAddr() == 0x2222)
    Assert(old_call.Kind() == CodeKindFnGlint && old_call.CodeIndex() == old.Index() && old_call.EntryAddr() == 0x1111)
    Assert(ct.GetCodeObject(old_call.CodeIndex()).Must().EntryAddr() == old_call.EntryAddr())
}
