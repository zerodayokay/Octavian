import cx
import oct_platform.vm
import std.raw
import trusted
import word

const HeliosTestMax: u64 = 0xFFFF_FFFF_FFFF_FFFF
const HeliosTestPc: u64 = 0x1000
const HeliosTestFloor: u64 = 0x2000
const HeliosTestRbp: u64 = HeliosTestFloor + 32
const HeliosTestStop: u64 = HeliosTestRbp + 16

HeliosTestRange(index: u32): vm.CodeRange {
    return vm.CodeRange(start: HeliosTestPc, end: HeliosTestPc + 100, code_index: index, cluster_id: 42)
}

HeliosTestDescriptor(index: u32): u64 {
    return 0x2000_0000 | u64(index)
}

test "NativeReg stages a private CT1.5 map and locates only the exact declared return PCs" {
    var table := try trusted.CodeTable.New(256, 16)
    defer table.Release()
    index := try table.AllocCodeObject(trusted.CodeKindHeliosFn, HeliosTestPc)
    range := HeliosTestRange(index)
    ranges := [range]
    snap := vm.CodeMapSnapshot.Of(ranges[..]) else {
        Assert(false)
        return
    }
    slot := EncodeMapSlot(-24, true) else {
        Assert(false)
        return
    }
    var words: [11]u32 = [4, 12, 35, 70, 92, 9, 9, 9, 9, 1, slot]
    staged := StageHeliosDefaultRoots(&table, range, words[..]) else {
        Assert(false)
        return
    }
    // Reusing the emitter's buffer must not change the registered table.
    words[1] = 13
    words[10] = 0
    for i in 0..100 {
        pc := HeliosTestPc + Trunc[u64](i)
        got := snap.Lookup(pc) else {
            Assert(false)
            return
        }
        root := staged.Locate(&got, pc, HeliosTestDescriptor(index), HeliosTestRbp, HeliosTestFloor, HeliosTestStop)
        if i == 12 || i == 35 || i == 70 || i == 92 {
            addr := root else {
                Assert(false)
                return
            }
            Assert(addr == HeliosTestRbp - 24)
        } else {
            Assert(root.IsNone())
        }
    }
}

test "NativeReg rejects a malformed or unconsolidated map before registration" {
    var table := try trusted.CodeTable.New(256, 16)
    defer table.Release()
    index := try table.AllocCodeObject(trusted.CodeKindHeliosFn, HeliosTestPc)
    range := HeliosTestRange(index)
    slot := EncodeMapSlot(-24, true) else {
        Assert(false)
        return
    }
    base: [11]u32 = [4, 12, 35, 70, 92, 9, 9, 9, 9, 1, slot]
    Assert(StageHeliosDefaultRoots(&table, range, base[0..10]).IsNone())
    cold_only: [9]u32 = [3, 35, 70, 92, 7, 7, 7, 1, slot]
    Assert(StageHeliosDefaultRoots(&table, range, cold_only[..]).IsNone())
    extra: [12]u32 = [4, 12, 35, 70, 92, 9, 9, 9, 9, 1, slot, 0]
    Assert(StageHeliosDefaultRoots(&table, range, extra[..]).IsNone())
    for m in [
        (at: 0, value: u32(3)), (at: 1, value: u32(0)), (at: 2, value: u32(12)),
        (at: 3, value: u32(34)), (at: 4, value: u32(70)), (at: 4, value: u32(100)),
        (at: 5, value: u32(1)), (at: 6, value: u32(0xFFFF_FFFF)), (at: 7, value: u32(7)),
        (at: 8, value: u32(10)), (at: 9, value: u32(0)), (at: 9, value: u32(2)),
        (at: 10, value: slot ^ 1), (at: 10, value: slot + 2),
    ] {
        var wrong := base
        wrong[m.at] = m.value
        Assert(StageHeliosDefaultRoots(&table, range, wrong[..]).IsNone())
    }
    var alias := range
    alias.code_index += table.CommittedLen()
    Assert(StageHeliosDefaultRoots(&table, alias, base[..]).IsNone())
    alias.code_index = 0xFFFF_FFFF
    Assert(StageHeliosDefaultRoots(&table, alias, base[..]).IsNone())
    var malformed := range
    malformed.end = malformed.start
    Assert(StageHeliosDefaultRoots(&table, malformed, base[..]).IsNone())
    malformed.end = malformed.start - 1
    Assert(StageHeliosDefaultRoots(&table, malformed, base[..]).IsNone())
    malformed.end = malformed.start + 0x1_0000_0000
    Assert(StageHeliosDefaultRoots(&table, malformed, base[..]).IsNone())
    malformed.start = 0
    malformed.end = range.end
    Assert(StageHeliosDefaultRoots(&table, malformed, base[..]).IsNone())
}

test "NativeReg refuses wrong extent, descriptor and code-table object" {
    var table := try trusted.CodeTable.New(256, 16)
    defer table.Release()
    index := try table.AllocCodeObject(trusted.CodeKindHeliosFn, HeliosTestPc)
    glint := try table.AllocCodeObject(trusted.CodeKindGlintFn, HeliosTestPc)
    osr := try table.AllocCodeObject(trusted.CodeKindHeliosOsr, HeliosTestPc)
    moved := try table.AllocCodeObject(trusted.CodeKindHeliosFn, HeliosTestPc + 8)
    freed := try table.AllocCodeObject(trusted.CodeKindHeliosFn, HeliosTestPc)
    Assert(table.FreeEntry(freed))
    range := HeliosTestRange(index)
    slot := EncodeMapSlot(-24, true) else {
        Assert(false)
        return
    }
    words: [11]u32 = [4, 12, 35, 70, 92, 9, 9, 9, 9, 1, slot]
    staged := StageHeliosDefaultRoots(&table, range, words[..]) else {
        Assert(false)
        return
    }
    pc := HeliosTestPc + 12
    for desc in [
        HeliosTestDescriptor(index) | (u64(1) << 63), HeliosTestDescriptor(index) | (u64(1) << 31),
        HeliosTestDescriptor(index) ^ 1, u64(0x1000_0000) | u64(index),
    ] {
        Assert(staged.Locate(&range, pc, desc, HeliosTestRbp, HeliosTestFloor, HeliosTestStop).IsNone())
    }
    desc := HeliosTestDescriptor(index)
    for wrong in [
        vm.CodeRange(start: range.start, end: range.end - 1, code_index: index, cluster_id: range.cluster_id),
        vm.CodeRange(start: range.start + 1, end: range.end, code_index: index, cluster_id: range.cluster_id),
        vm.CodeRange(start: range.start, end: range.end, code_index: index, cluster_id: range.cluster_id + 1),
        HeliosTestRange(glint),
    ] {
        Assert(staged.Locate(&wrong, pc, desc, HeliosTestRbp, HeliosTestFloor, HeliosTestStop).IsNone())
    }
    for wrong_index in [glint, osr, moved, freed] {
        wrong := HeliosTestRange(wrong_index)
        pending := StageHeliosDefaultRoots(&table, wrong, words[..]) else {
            Assert(false)
            return
        }
        Assert(pending.Locate(&wrong, pc, HeliosTestDescriptor(wrong_index), HeliosTestRbp, HeliosTestFloor, HeliosTestStop).IsNone())
    }

    prepared := try trusted.CodeTable.NewPrepared(256, 16)
    defer prepared.Release()
    reserve := try prepared.ReservePreparedCodeObject(trusted.CodeKindHeliosFn)
    reserved_range := HeliosTestRange(reserve.Index())
    unpub := StageHeliosDefaultRoots(&prepared, reserved_range, words[..]) else {
        Assert(false)
        return
    }
    Assert(unpub.Locate(&reserved_range, pc, HeliosTestDescriptor(reserve.Index()), HeliosTestRbp, HeliosTestFloor, HeliosTestStop).IsNone())
    Assert(prepared.CancelPreparedCodeObjectReservation(&reserve))
    next := try prepared.ReservePreparedCodeObject(trusted.CodeKindHeliosFn)
    defer Assert(prepared.CancelPreparedCodeObjectReservation(&next))
    Assert(next.Index() != reserve.Index())
    Assert(unpub.Locate(&reserved_range, pc, HeliosTestDescriptor(reserve.Index()), HeliosTestRbp, HeliosTestFloor, HeliosTestStop).IsNone())
}

test "NativeReg keeps exact unsigned return offsets and accepts the full address bounds" {
    start := HeliosTestMax - 0xFFFF_FFFF
    var table := try trusted.CodeTable.New(256, 16)
    defer table.Release()
    index := try table.AllocCodeObject(trusted.CodeKindHeliosFn, start)
    range := vm.CodeRange(start: start, end: HeliosTestMax, code_index: index, cluster_id: 42)
    slot := EncodeMapSlot(-24, true) else {
        Assert(false)
        return
    }
    words: [11]u32 = [4, 1, 0x8000_0000, 0x8000_0002, 0xFFFF_FFFE, 9, 9, 9, 9, 1, slot]
    staged := StageHeliosDefaultRoots(&table, range, words[..]) else {
        Assert(false)
        return
    }
    rbp := HeliosTestMax - 31
    floor := rbp - 24
    stop := rbp + 16
    for pc in [start + 1, start + 0x8000_0000, start + 0x8000_0002, range.end - 1] {
        addr := staged.Locate(&range, pc, HeliosTestDescriptor(index), rbp, floor, stop) else {
            Assert(false)
            return
        }
        Assert(addr == floor)
    }
    for pc in [start, start + 0x7FFF_FFFF, start + 0x8000_0001, range.end - 2, range.end] {
        Assert(staged.Locate(&range, pc, HeliosTestDescriptor(index), rbp, floor, stop).IsNone())
    }
}

test "NativeReg bounds the tagged word and header before returning a scalar address" {
    var table := try trusted.CodeTable.New(256, 16)
    defer table.Release()
    index := try table.AllocCodeObject(trusted.CodeKindHeliosFn, HeliosTestPc)
    range := HeliosTestRange(index)
    slot := EncodeMapSlot(-24, true) else {
        Assert(false)
        return
    }
    words: [11]u32 = [4, 12, 35, 70, 92, 9, 9, 9, 9, 1, slot]
    staged := StageHeliosDefaultRoots(&table, range, words[..]) else {
        Assert(false)
        return
    }
    desc := HeliosTestDescriptor(index)
    pc := range.start + 12
    Assert(staged.Locate(&range, range.start - 1, desc, HeliosTestRbp, HeliosTestFloor, HeliosTestStop).IsNone())
    Assert(staged.Locate(&range, range.end, desc, HeliosTestRbp, HeliosTestFloor, HeliosTestStop).IsNone())
    Assert(!staged.Locate(&range, pc, desc, HeliosTestRbp, HeliosTestRbp - 24, HeliosTestStop).IsNone())
    for b in [
        (fp: HeliosTestRbp + 8, lo: HeliosTestFloor, hi: HeliosTestStop + 16),
        (fp: HeliosTestRbp, lo: HeliosTestRbp - 23, hi: HeliosTestStop),
        (fp: HeliosTestRbp, lo: HeliosTestRbp + 8, hi: HeliosTestStop),
        (fp: HeliosTestRbp, lo: HeliosTestFloor, hi: HeliosTestStop - 1),
        (fp: HeliosTestRbp, lo: HeliosTestFloor, hi: HeliosTestRbp - 1),
        (fp: u64(16), lo: u64(0), hi: u64(32)),
        (fp: HeliosTestMax - 15, lo: HeliosTestMax - 255, hi: HeliosTestMax),
    ] {
        Assert(staged.Locate(&range, pc, desc, b.fp, b.lo, b.hi).IsNone())
    }
}

const HeliosTestBefore: word.Value = 0xFFFB_0000_0000_0011
const HeliosTestAfter: word.Value = 0xFFFB_0000_0000_02A0
const HeliosTestFrameAt: int = 8
const HeliosTestEntryAt: int = HeliosTestFrameAt + 6
const HeliosTestClosureAt: int = HeliosTestFrameAt - 3
const HeliosTestSlots: int = HeliosTestEntryAt + 38

struct HeliosRelocator {
    native: int
    lumen: int
    vm_calls: int
    seen: word.Value
}

impl RootVisitor for HeliosRelocator {
    VmCells(mut self, vs: mut VmStack, lo: u64, hi: u64) {
        self.vm_calls += 1
        var at := lo
        for at < hi {
            if vs.ReadCell(at) == HeliosTestBefore {
                vs.WriteCell(at, HeliosTestAfter)
                self.lumen += 1
            }
            at += 8
        }
    }
}

impl HeliosRootVisitor for HeliosRelocator {
    TaggedRoot(mut self, slot: mut word.Value) {
        self.seen = *slot
        *slot = HeliosTestAfter
        self.native += 1
    }
}

HeliosTestAddress(slot: &word.Value): u64 {
    return u64(raw.Addr(raw.Of(slot)))
}

HeliosVisitRejected(c: &cx.Cx, vs: mut VmStack, table: &trusted.CodeTable, staged: &HeliosDefaultRoots,
    snapshot: &vm.CodeMapSnapshot, slots: mut []word.Value): bool {
    var visit := HeliosRelocator(native: 0, lumen: 0, vm_calls: 0, seen: 0)
    _ = WalkOwnedHeliosRoots(c, vs, table, staged, snapshot, slots, mut visit) else { return visit.native == 0 && visit.vm_calls == 0 }
    return false
}

test "NativeReg visits only the owned tagged closure across Validate and every cold return" {
    var table := try trusted.CodeTable.New(256, 16)
    defer table.Release()
    var other := try trusted.CodeTable.New(256, 16)
    defer other.Release()
    index := try table.AllocCodeObject(trusted.CodeKindHeliosFn, HeliosTestPc)
    Assert((try other.AllocCodeObject(trusted.CodeKindHeliosFn, HeliosTestPc)) == index)
    fn_index := try table.AllocRayFunction(1, 2)
    native_index := try table.AllocFunction(trusted.CodeKindNative, 0, 0, 1, 2)
    wasm_index := try table.AllocFunction(trusted.CodeKindFnWasm, HeliosTestPc, 0, 1, 2)
    range := HeliosTestRange(index)
    ranges := [range]
    snap := vm.CodeMapSnapshot.Of(ranges[..]).Must()
    map: [11]u32 = [4, 12, 35, 70, 92, 9, 9, 9, 9, 1, EncodeMapSlot(-24, true).Must()]
    staged := StageHeliosDefaultRoots(&table, range, map[..]).Must()
    foreign := StageHeliosDefaultRoots(&other, range, map[..]).Must()
    var vs := try VmStack.New(65_536, 65_536)
    defer vs.Release()
    var c := cx.NewCx()
    c.vm_base = Trunc[uint](vs.Base())
    var storage: [HeliosTestSlots + 1]word.Value = [0; HeliosTestSlots + 1]
    align := Trunc[int]((HeliosTestAddress(&storage[0]) >> 3) & 1)
    var slots := mut storage[align..align + HeliosTestSlots]
    rbp := HeliosTestAddress(&slots[HeliosTestFrameAt])
    entry := HeliosTestAddress(&slots[HeliosTestEntryAt])
    c.entry_top = Trunc[uint](entry)
    c.exit_fp = Trunc[uint](rbp)
    outer := PushTestFrame(mut vs, mut c, fn_index, 1, 2, 0, false)
    marker := PushTestMarker(mut vs, mut c, entry)
    lumen := PushTestFrame(mut vs, mut c, fn_index, 1, 2, 0, true)
    slots[HeliosTestFrameAt] = entry
    slots[HeliosTestFrameAt - 1] = HeliosTestDescriptor(index)
    slots[HeliosTestFrameAt - 2] = lumen
    slots[HeliosTestEntryAt] = c.vm_sp
    slots[HeliosTestEntryAt + 5] = entry
    slots[HeliosTestClosureAt - 1] = HeliosTestBefore
    slots[HeliosTestFrameAt + 2] = HeliosTestBefore
    reserved := lumen + ((CellArgsBase + 1) << 3)
    vs.WriteCell(reserved, HeliosTestBefore)
    var before: [HeliosTestSlots]word.Value = [0; HeliosTestSlots]

    for off in [u64(12), 35, 70, 92] {
        c.exit_pc = Trunc[uint](range.start + off)
        slots[HeliosTestClosureAt] = HeliosTestBefore
        (mut before[..]).CopyFrom(slots[..])
        vs.WriteFrameCell(lumen, CellCallee, HeliosTestBefore)
        vs.WriteFrameCell(outer, CellThis, HeliosTestBefore)
        var reloc := HeliosRelocator(native: 0, lumen: 0, vm_calls: 0, seen: 0)
        counts := try WalkOwnedHeliosRoots(&c, mut vs, &table, &staged, &snap, slots, mut reloc)
        Assert(counts.activations == 1 && counts.frames == 2 && counts.cells == 10)
        Assert(reloc.native == 1 && reloc.lumen == 2 && reloc.vm_calls == 2 && reloc.seen == HeliosTestBefore)
        Assert(slots[HeliosTestClosureAt] == HeliosTestAfter && vs.ReadFrameCell(lumen, CellCallee) == HeliosTestAfter)
        Assert(vs.ReadFrameCell(outer, CellThis) == HeliosTestAfter)
        Assert(word.IsObject(slots[HeliosTestClosureAt]) && word.RefIndex(slots[HeliosTestClosureAt]) == 0x2A0)
        for i in 0..HeliosTestSlots {
            if i != HeliosTestClosureAt {
                Assert(slots[i] == before[i])
            }
        }
        Assert(vs.ReadCell(reserved) == HeliosTestBefore)
    }
    c.exit_pc = Trunc[uint](range.start + 12)
    slots[HeliosTestClosureAt] = HeliosTestBefore
    vs.WriteFrameCell(lumen, CellCallee, HeliosTestBefore)
    vs.WriteFrameCell(outer, CellThis, HeliosTestBefore)
    Assert(HeliosVisitRejected(&c, mut vs, &table, &foreign, &snap, slots))
    var wrong := range
    wrong.end -= 1
    short_range := [wrong]
    short_snap := vm.CodeMapSnapshot.Of(short_range[..]).Must()
    Assert(HeliosVisitRejected(&c, mut vs, &table, &staged, &short_snap, slots))
    wrong = range
    wrong.cluster_id += 1
    foreign_range := [wrong]
    foreign_snap := vm.CodeMapSnapshot.Of(foreign_range[..]).Must()
    Assert(HeliosVisitRejected(&c, mut vs, &table, &staged, &foreign_snap, slots))
    Assert(HeliosVisitRejected(&c, mut vs, &table, &staged, &snap, mut slots[..0]))
    Assert(HeliosVisitRejected(&c, mut vs, &table, &staged, &snap, mut slots[..HeliosTestSlots - 1]))
    Assert(HeliosVisitRejected(&c, mut vs, &table, &staged, &snap, mut slots[HeliosTestClosureAt + 1..]))

    var duplicate: [HeliosTestSlots]word.Value = [0; HeliosTestSlots]
    (mut duplicate[..]).CopyFrom(slots[..])
    Assert(HeliosVisitRejected(&c, mut vs, &table, &staged, &snap, mut duplicate[..]))
    Assert(duplicate[HeliosTestClosureAt] == HeliosTestBefore)
    for pc in [range.start, range.start + 11, range.start + 13, range.end] {
        c.exit_pc = Trunc[uint](pc)
        Assert(HeliosVisitRejected(&c, mut vs, &table, &staged, &snap, slots))
    }
    c.exit_pc = Trunc[uint](range.start + 12)
    c.exit_fp = Trunc[uint](rbp + 16)
    Assert(HeliosVisitRejected(&c, mut vs, &table, &staged, &snap, slots))
    c.exit_fp = Trunc[uint](rbp)
    for m in [
        (at: HeliosTestFrameAt, value: entry + 16),
        (at: HeliosTestFrameAt - 1, value: HeliosTestDescriptor(index) | (u64(1) << 32)),
        (at: HeliosTestFrameAt - 2, value: lumen + 8),
        (at: HeliosTestEntryAt, value: c.vm_sp - 8),
        (at: HeliosTestEntryAt + 1, value: entry),
        (at: HeliosTestEntryAt + 2, value: rbp),
        (at: HeliosTestEntryAt + 3, value: u64(c.exit_pc)),
        (at: HeliosTestEntryAt + 5, value: entry + 16),
        (at: HeliosTestClosureAt, value: u64(word.HiObject) << 32),
        (at: HeliosTestClosureAt, value: HeliosTestAfter),
    ] {
        old := slots[m.at]
        slots[m.at] = m.value
        Assert(HeliosVisitRejected(&c, mut vs, &table, &staged, &snap, slots))
        Assert(slots[m.at] == m.value)
        slots[m.at] = old
    }
    vs.WriteFrameCell(marker, CellReturnState, entry + 16)
    Assert(HeliosVisitRejected(&c, mut vs, &table, &staged, &snap, slots))
    vs.WriteFrameCell(marker, CellReturnState, entry)
    for code_cell in [EncodeLumenCodeCell(fn_index, false), EncodeLumenCodeCell(index, true),
        EncodeLumenCodeCell(native_index, true), EncodeLumenCodeCell(wasm_index, true),
        EncodeLumenCodeCell(fn_index + 16, true), EncodeLumenCodeCell(fn_index, true) | (u64(1) << 63)] {
        vs.WriteFrameCell(lumen, CellCodeRecord, code_cell)
        Assert(HeliosVisitRejected(&c, mut vs, &table, &staged, &snap, slots))
    }
    vs.WriteFrameCell(lumen, CellCodeRecord, EncodeLumenCodeCell(fn_index, true))
    c.vm_sp -= 8
    slots[HeliosTestEntryAt] = c.vm_sp
    Assert(HeliosVisitRejected(&c, mut vs, &table, &staged, &snap, slots))
    c.vm_sp += 8
    slots[HeliosTestEntryAt] = c.vm_sp
    vs.WriteFrameCell(outer, CellCallerVmSp, 8)
    Assert(HeliosVisitRejected(&c, mut vs, &table, &staged, &snap, slots))
    Assert(vs.ReadFrameCell(lumen, CellCallee) == HeliosTestBefore && vs.ReadFrameCell(outer, CellThis) == HeliosTestBefore)
    Assert(slots[HeliosTestClosureAt] == HeliosTestBefore)
}

struct HeliosLiveBadVisitor {
    replacement: word.Value
}

impl RootVisitor for HeliosLiveBadVisitor {
    VmCells(mut self, vs: mut VmStack, lo: u64, hi: u64) {
        _ = self
        _ = vs
        _ = lo
        _ = hi
    }
}

impl HeliosRootVisitor for HeliosLiveBadVisitor {
    TaggedRoot(mut self, slot: mut word.Value) {
        *slot = self.replacement
    }
}

HeliosLiveRejected(c: &cx.Cx, vs: mut VmStack, table: &trusted.CodeTable, frame: &LiveHeliosFrames): bool {
    var visit := HeliosRelocator(native: 0, lumen: 0, vm_calls: 0, seen: 0)
    _ = WalkLiveHeliosRoots(c, vs, table, frame, mut visit) else { return visit.native == 0 }
    return false
}

HeliosLiveColdRejected(c: &cx.Cx, vs: mut VmStack, table: &trusted.CodeTable, frame: &LiveHeliosFrames,
    env_addr: u64, env_size: u64): bool {
    _ = CheckLiveHeliosColdExit(c, vs, table, frame, env_addr, env_size) else { return true }
    return false
}

HeliosLivePublish(cs: &vm.CodeSpace, ranges: [3]vm.CodeRange): bool {
    var g := cs.Lock()
    defer g.Unlock()
    snap := vm.CodeMapSnapshot.Of(ranges[..]) else { return false }
    _ = g.Publish(&snap) else { return false }
    return true
}

test "NativeReg walks live Win64 Helios activation, rewrites [rbp - 24], and rejects invalid frames" {
    if Target.os != Os.Windows || Target.arch != Arch.X64 {
        return
    }
    var cs := vm.CodeSpace.New(1).Must()
    defer cs.Release()
    var table := try trusted.CodeTable.New(256, 16)
    defer table.Release()
    var other := try trusted.CodeTable.New(256, 16)
    defer other.Release()
    var g := cs.Lock()
    chunk := g.NewChunk().Must().chunk
    g.Unlock()
    base := chunk.Base()
    ray_idx := try table.AllocCodeObject(trusted.CodeKindSharedStubs, base)
    entry_idx := try table.AllocCodeObject(trusted.CodeKindEntryStub, base + 0x100)
    helios_idx := try table.AllocCodeObject(trusted.CodeKindHeliosFn, base + 0x200)
    _ = try other.AllocCodeObject(trusted.CodeKindSharedStubs, base)
    _ = try other.AllocCodeObject(trusted.CodeKindEntryStub, base + 0x100)
    _ = try other.AllocCodeObject(trusted.CodeKindHeliosFn, base + 0x200)
    fn_index := try table.AllocFunction(trusted.CodeKindFnHeliosO1, base + 0x200, helios_idx, 1, 2)
    other_fn := try table.AllocFunction(trusted.CodeKindFnHeliosO1, base + 0x200, helios_idx, 1, 2)
    _ = other_fn
    ray := vm.CodeRange(start: base, end: base + 0x100, code_index: ray_idx, cluster_id: 42)
    entry_range := vm.CodeRange(start: base + 0x100, end: base + 0x200, code_index: entry_idx, cluster_id: 42)
    helios_range := vm.CodeRange(start: base + 0x200, end: base + 0x300, code_index: helios_idx, cluster_id: 42)
    Assert(HeliosLivePublish(&cs, [ray, entry_range, helios_range]))

    helios_map: [11]u32 = [4, 12, 35, 70, 92, 9, 9, 9, 9, 1, EncodeMapSlot(-24, true).Must()]
    ray_maps: [10]u32 = [4, 8, 16, 24, 32, 9, 9, 9, 9, 0]
    staged := StageHeliosDefaultRoots(&table, helios_range, helios_map[..]).Must()
    foreign := StageHeliosDefaultRoots(&other, helios_range, helios_map[..]).Must()
    entry_return := entry_range.start + 16
    var live_frame := LiveHeliosFrames(
        roots: staged,
        ray: ray,
        ray_maps: ray_maps,
        entry_return: entry_return,
        stack_bytes: 56,
        function: fn_index,
    )

    var vs := try VmStack.New(65_536, 65_536)
    defer vs.Release()
    var c := cx.NewCx()
    c.vm_base = Trunc[uint](vs.Base())
    c.vm_limit = vs.CommittedBytes()
    c.js_depth = 1
    c.js_depth_limit = 8
    c.realm = 0x4000

    var storage: [140]word.Value = [0; 140]
    align := Trunc[int]((HeliosTestAddress(&storage[0]) >> 3) & 1)
    var slots := mut storage[align..align + 136]
    frame_at := 40
    entry_at := frame_at + 6
    closure_at := frame_at - 3
    rbp := HeliosTestAddress(&slots[frame_at])
    entry := HeliosTestAddress(&slots[entry_at])
    env_addr := HeliosTestAddress(&slots[entry_at + 38])
    c.entry_top = Trunc[uint](entry)
    c.exit_fp = Trunc[uint](rbp)

    outer := PushTestFrame(mut vs, mut c, fn_index, 1, 2, 0, false)
    marker := PushTestMarker(mut vs, mut c, entry)
    lumen := PushTestFrame(mut vs, mut c, fn_index, 1, 2, 0, true)
    vs.WriteFrameCell(lumen, CellCallerRealm, u64(c.realm))
    slots[frame_at + 1] = entry_return
    slots[frame_at] = entry
    slots[frame_at - 1] = HeliosTestDescriptor(helios_idx)
    slots[frame_at - 2] = lumen
    slots[closure_at - 1] = HeliosTestBefore
    slots[frame_at + 2] = HeliosTestBefore
    slots[entry_at] = c.vm_sp
    slots[entry_at + 4] = u64(c.realm)
    slots[entry_at + 5] = entry
    slots[entry_at + 6] = env_addr
    reserved := lumen + ((CellArgsBase + 1) << 3)
    vs.WriteCell(reserved, HeliosTestBefore)

    for off in [u64(12), 35, 70, 92] {
        c.exit_pc = Trunc[uint](helios_range.start + off)
        slots[closure_at] = HeliosTestBefore
        vs.WriteFrameCell(lumen, CellCallee, HeliosTestBefore)
        vs.WriteFrameCell(outer, CellThis, HeliosTestBefore)
        var reloc := HeliosRelocator(native: 0, lumen: 0, vm_calls: 0, seen: 0)
        counts := try WalkLiveHeliosRoots(&c, mut vs, &table, &live_frame, mut reloc)
        Assert(counts.activations == 1 && counts.frames == 2 && counts.cells == 10)
        Assert(reloc.native == 1 && reloc.lumen == 2 && reloc.vm_calls == 2 && reloc.seen == HeliosTestBefore)
        Assert(slots[closure_at] == HeliosTestAfter && vs.ReadFrameCell(lumen, CellCallee) == HeliosTestAfter)
        Assert(vs.ReadFrameCell(outer, CellThis) == HeliosTestAfter)
        Assert(slots[frame_at - 2] == lumen && slots[closure_at - 1] == HeliosTestBefore && slots[frame_at + 2] == HeliosTestBefore)
        Assert(vs.ReadCell(reserved) == HeliosTestBefore)
    }

    // Restore clean baseline for negative checks.
    c.exit_pc = Trunc[uint](helios_range.start + 12)
    slots[closure_at] = HeliosTestBefore
    vs.WriteFrameCell(lumen, CellCallee, HeliosTestBefore)
    vs.WriteFrameCell(outer, CellThis, HeliosTestBefore)

    // Foreign code table and missing entry_top.
    var foreign_frame := LiveHeliosFrames(
        roots: foreign, ray: ray, ray_maps: ray_maps, entry_return: entry_return, stack_bytes: 56, function: fn_index,
    )
    Assert(HeliosLiveRejected(&c, mut vs, &table, &foreign_frame))
    c.entry_top = 0
    Assert(HeliosLiveRejected(&c, mut vs, &table, &live_frame))
    c.entry_top = Trunc[uint](entry)

    // Invalid exit.pc values.
    for bad_pc in [helios_range.start, helios_range.start + 11, helios_range.start + 13, helios_range.end, entry_return] {
        c.exit_pc = Trunc[uint](bad_pc)
        Assert(HeliosLiveRejected(&c, mut vs, &table, &live_frame))
    }
    c.exit_pc = Trunc[uint](helios_range.start + 12)

    // Mismatched route_pc (frame vs CodeMap vs entry_return).
    slots[frame_at + 1] = entry_return + 4
    Assert(HeliosLiveRejected(&c, mut vs, &table, &live_frame))
    slots[frame_at + 1] = ray.start + 8
    live_frame.entry_return = ray.start + 8
    Assert(HeliosLiveRejected(&c, mut vs, &table, &live_frame))
    live_frame.entry_return = entry_return
    slots[frame_at + 1] = entry_return

    // Wrong stack_bytes or unshifted route_pc.
    for bad_bytes in [u64(16), 48, 0x1_0000_0000, 0xFFFF_FFFF_FFFF_FFFF] {
        live_frame.stack_bytes = bad_bytes
        Assert(HeliosLiveRejected(&c, mut vs, &table, &live_frame))
    }
    live_frame.stack_bytes = 56
    slots[frame_at + 1] = entry_range.start
    live_frame.entry_return = entry_range.start
    Assert(HeliosLiveRejected(&c, mut vs, &table, &live_frame))
    live_frame.entry_return = entry_return
    slots[frame_at + 1] = entry_return
    c.js_depth = 0
    Assert(HeliosLiveRejected(&c, mut vs, &table, &live_frame))
    c.js_depth = 1

    // Mismatched ray / ray_maps.
    live_frame.ray.cluster_id += 1
    Assert(HeliosLiveRejected(&c, mut vs, &table, &live_frame))
    live_frame.ray.cluster_id = 42
    live_frame.ray_maps[9] = 1
    Assert(HeliosLiveRejected(&c, mut vs, &table, &live_frame))
    live_frame.ray_maps[9] = 0

    // Corrupted [rbp - 16] lumen_fp, [rbp - 8] descriptor, [rbp - 24] non-object, wrong function.
    slots[frame_at - 2] = lumen + 8
    Assert(HeliosLiveRejected(&c, mut vs, &table, &live_frame))
    slots[frame_at - 2] = lumen
    slots[frame_at - 1] = HeliosTestDescriptor(helios_idx) | (u64(1) << 32)
    Assert(HeliosLiveRejected(&c, mut vs, &table, &live_frame))
    slots[frame_at - 1] = HeliosTestDescriptor(helios_idx)
    for bad_slot in [word.BoxInt32(7), word.Undefined, u64(word.HiObject) << 32] {
        slots[closure_at] = bad_slot
        Assert(HeliosLiveRejected(&c, mut vs, &table, &live_frame))
    }
    slots[closure_at] = HeliosTestBefore
    live_frame.function = fn_index + 1
    Assert(HeliosLiveRejected(&c, mut vs, &table, &live_frame))
    live_frame.function = fn_index

    // Non-args-only Lumen frame or bad marker.
    vs.WriteFrameCell(lumen, CellCodeRecord, EncodeLumenCodeCell(fn_index, false))
    Assert(HeliosLiveRejected(&c, mut vs, &table, &live_frame))
    vs.WriteFrameCell(lumen, CellCodeRecord, EncodeLumenCodeCell(fn_index, true))
    vs.WriteFrameCell(marker, CellReturnState, entry + 16)
    Assert(HeliosLiveRejected(&c, mut vs, &table, &live_frame))
    vs.WriteFrameCell(marker, CellReturnState, entry)

    // Visitor producing non-object or zero index is rejected without overwriting [rbp - 24].
    for bad_rep in [word.BoxInt32(9), u64(word.HiObject) << 32] {
        var bad_visit := HeliosLiveBadVisitor(replacement: bad_rep)
        slots[closure_at] = HeliosTestBefore
        rejected := match WalkLiveHeliosRoots(&c, mut vs, &table, &live_frame, mut bad_visit) {
            ok(_) { false }
            err(_) { true }
        }
        Assert(rejected && slots[closure_at] == HeliosTestBefore)
    }

    // CheckLiveHeliosColdExit accepts the three cold PCs at js_depth == 0 without mutating roots,
    // and rejects words[1] (Validate), unvalidated env loans, exceeding js_depth_limit, or forged frames.
    c.js_depth = 0
    for off in [u64(35), 70, 92] {
        c.exit_pc = Trunc[uint](helios_range.start + off)
        counts := try CheckLiveHeliosColdExit(&c, mut vs, &table, &live_frame, env_addr, 64)
        Assert(counts.activations == 1 && counts.frames == 2)
        Assert(slots[closure_at] == HeliosTestBefore && vs.ReadFrameCell(lumen, CellCallee) == HeliosTestBefore)
    }
    c.exit_pc = Trunc[uint](helios_range.start + 12)
    Assert(HeliosLiveColdRejected(&c, mut vs, &table, &live_frame, env_addr, 64))
    c.exit_pc = Trunc[uint](helios_range.start + 35)
    for bad_env in [u64(0), env_addr + 8, entry + 16] {
        Assert(HeliosLiveColdRejected(&c, mut vs, &table, &live_frame, bad_env, 64))
    }
    Assert(HeliosLiveColdRejected(&c, mut vs, &table, &live_frame, env_addr, 0))
    Assert(HeliosLiveColdRejected(&c, mut vs, &table, &live_frame, env_addr, 1 << 30))
    c.js_depth = c.js_depth_limit + 1
    Assert(HeliosLiveColdRejected(&c, mut vs, &table, &live_frame, env_addr, 64))
    c.js_depth = 0
    slots[frame_at - 2] = lumen + 8
    Assert(HeliosLiveColdRejected(&c, mut vs, &table, &live_frame, env_addr, 64))
    slots[frame_at - 2] = lumen
    slots[closure_at] = HeliosTestAfter
    Assert(HeliosLiveColdRejected(&c, mut vs, &table, &live_frame, env_addr, 64))
    slots[closure_at] = HeliosTestBefore
    c.entry_top = 0
    Assert(HeliosLiveColdRejected(&c, mut vs, &table, &live_frame, env_addr, 64))
    c.entry_top = Trunc[uint](entry)
}

WasmTestDescriptor(index: u32): u64 {
    return (u64(FrameKindWasm) << 28) | u64(index)
}

WasmPublish2(cs: &vm.CodeSpace, ranges: [2]vm.CodeRange): bool {
    var g := cs.Lock()
    defer g.Unlock()
    snap := vm.CodeMapSnapshot.Of(ranges[..]) else { return false }
    _ = g.Publish(&snap) else { return false }
    return true
}

WasmPublish1(cs: &vm.CodeSpace, ranges: [1]vm.CodeRange): bool {
    var g := cs.Lock()
    defer g.Unlock()
    snap := vm.CodeMapSnapshot.Of(ranges[..]) else { return false }
    _ = g.Publish(&snap) else { return false }
    return true
}

WasmPublish4(cs: &vm.CodeSpace, ranges: [4]vm.CodeRange): bool {
    var g := cs.Lock()
    defer g.Unlock()
    snap := vm.CodeMapSnapshot.Of(ranges[..]) else { return false }
    _ = g.Publish(&snap) else { return false }
    return true
}

WasmSnapshotFails[P: LiveNativeMapProvider](
    c: &cx.Cx,
    table: &trusted.CodeTable,
    provider: &P,
    out: mut List[u64],
): bool {
    _ = SnapshotLiveNativeRoots(c, table, provider, out) else { return true }
    return false
}

test "FrameKindWasm: StageVariableStackMap accepts Wasm spill slots <= -16 and rejects -8 or bad kind" {
    var table := try trusted.CodeTable.New(256, 16)
    defer table.Release()
    wasm_idx := try table.AllocCodeObject(trusted.CodeKindWasmFn, HeliosTestPc)
    range := HeliosTestRange(wasm_idx)
    slot_m16 := EncodeMapSlot(-16, true).Must()
    slot_m24 := EncodeMapSlot(-24, true).Must()
    slot_m8 := EncodeMapSlot(-8, true).Must()

    wasm_words: [6]u32 = [1, 20, 3, 2, slot_m16, slot_m24]
    staged := StageVariableStackMap(&table, range, FrameKindWasm, wasm_words[..]) else {
        Assert(false)
        return
    }
    Assert(staged.frame_kind == FrameKindWasm)

    // Helios frames must still reject -16 (reserved for lumen_fp); only Wasm allows -16.
    Assert(StageVariableStackMap(&table, range, 2, wasm_words[..]).IsNone())

    // Descriptor slot at [rbp - 8] must always be rejected even for Wasm.
    bad_desc_slot: [5]u32 = [1, 20, 3, 1, slot_m8]
    Assert(StageVariableStackMap(&table, range, FrameKindWasm, bad_desc_slot[..]).IsNone())

    // Unknown frame kinds are rejected.
    valid_m24: [5]u32 = [1, 20, 3, 1, slot_m24]
    for bad_kind in [u32(0), 3, 5, 7] {
        Assert(StageVariableStackMap(&table, range, bad_kind, valid_m24[..]).IsNone())
    }
}

test "FrameKindWasm: zero-root numeric Wasm frame walks cleanly across JS-import safepoint" (sys: &System) {
    var cs := vm.CodeSpace.New(1).Must()
    defer cs.Release()
    var table := try trusted.CodeTable.New(256, 16)
    defer table.Release()
    var g := cs.Lock()
    chunk := g.NewChunk().Must().chunk
    g.Unlock()
    base := chunk.Base()

    wasm_idx := try table.AllocCodeObject(trusted.CodeKindWasmFn, base + 0x100)
    fn_index := try table.AllocRayFunction(1, 2)
    wasm_range := vm.CodeRange(start: base + 0x100, end: base + 0x200, code_index: wasm_idx, cluster_id: 7)
    Assert(WasmPublish1(&cs, [wasm_range]))

    var vs := try VmStack.New(65_536, 65_536)
    defer vs.Release()
    var c := cx.NewCx()
    c.vm_base = Trunc[uint](vs.Base())

    var storage: [96]word.Value = [0; 96]
    align := Trunc[int]((HeliosTestAddress(&storage[0]) >> 3) & 1)
    var slots := mut storage[align..align + 94]
    frame_at := 20
    entry_at := frame_at + 6
    rbp := HeliosTestAddress(&slots[frame_at])
    entry := HeliosTestAddress(&slots[entry_at])

    outer_lumen := PushTestFrame(mut vs, mut c, fn_index, 1, 2, 0, false)
    _ = PushTestMarker(mut vs, mut c, entry)
    vs.WriteFrameCell(outer_lumen, CellThis, HeliosTestBefore)

    slots[frame_at + 1] = wasm_range.start + 4
    slots[frame_at] = entry
    slots[frame_at - 1] = WasmTestDescriptor(wasm_idx)
    slots[entry_at] = c.vm_sp
    slots[entry_at + 5] = entry

    c.entry_top = Trunc[uint](entry)
    c.exit_fp = Trunc[uint](rbp)
    c.exit_pc = Trunc[uint](wasm_range.start + 16)

    // Empty provider (LookupFrameMap returns none): numeric Wasm frame fast-paths cleanly with 0 roots.
    empty_maps: [0]LiveNativeFrameMap = []
    prov := SliceNativeMapProvider(maps: empty_maps[..])
    var snapped := List[u64].New(sys.arena)
    Assert(try SnapshotLiveNativeRoots(&c, &table, &prov, mut snapped))
    Assert(snapped.Items().Len() == 0)
    try WriteBackLiveNativeRoots(&c, &table, &prov, snapped.Items())

    // Full WalkLiveNativeChain walks both the numeric Wasm native frame (0 roots) and Lumen VM stack roots.
    var reloc := HeliosRelocator(native: 0, lumen: 0, vm_calls: 0, seen: 0)
    counts := try WalkLiveNativeChain(&c, mut vs, &table, empty_maps[..], mut reloc)
    Assert(counts.activations == 1 && counts.frames == 1)
    Assert(reloc.native == 0 && reloc.lumen == 1)
    Assert(vs.ReadFrameCell(outer_lumen, CellThis) == HeliosTestAfter)
}

test "FrameKindWasm: spilled GC roots snapshot and write back across mixed Wasm call chain" (sys: &System) {
    var cs := vm.CodeSpace.New(1).Must()
    defer cs.Release()
    var table := try trusted.CodeTable.New(256, 16)
    defer table.Release()
    var g := cs.Lock()
    chunk := g.NewChunk().Must().chunk
    g.Unlock()
    base := chunk.Base()

    outer_idx := try table.AllocCodeObject(trusted.CodeKindWasmFn, base + 0x100)
    inner_idx := try table.AllocCodeObject(trusted.CodeKindWasmFn, base + 0x200)
    outer_range := vm.CodeRange(start: base + 0x100, end: base + 0x200, code_index: outer_idx, cluster_id: 9)
    inner_range := vm.CodeRange(start: base + 0x200, end: base + 0x300, code_index: inner_idx, cluster_id: 9)
    Assert(WasmPublish2(&cs, [outer_range, inner_range]))

    // Outer Wasm frame spills two tagged GC roots at [rbp - 16] and [rbp - 24] at safepoint PC offset 20.
    // Inner Wasm frame is pure numeric with no registered frame map (0 GC roots).
    outer_smap: [6]u32 = [1, 20, 3, 2, EncodeMapSlot(-16, true).Must(), EncodeMapSlot(-24, true).Must()]
    staged_outer := StageVariableStackMap(&table, outer_range, FrameKindWasm, outer_smap[..]).Must()
    maps := [staged_outer]
    prov := SliceNativeMapProvider(maps: maps[..])

    var storage: [112]word.Value = [0; 112]
    align := Trunc[int]((HeliosTestAddress(&storage[0]) >> 3) & 1)
    var slots := mut storage[align..align + 110]
    inner_at := 16
    outer_at := 26
    entry_at := outer_at + 6
    inner_rbp := HeliosTestAddress(&slots[inner_at])
    outer_rbp := HeliosTestAddress(&slots[outer_at])
    entry := HeliosTestAddress(&slots[entry_at])

    root1_before: word.Value = 0xFFFB_0000_0000_0041
    root2_before: word.Value = 0xFFFB_0000_0000_0082
    root1_after: word.Value = 0xFFFB_0000_0000_0441
    root2_after: word.Value = 0xFFFB_0000_0000_0882
    untagged_sentinel: u64 = 0x1234_5678_9ABC_DEF0

    slots[inner_at + 1] = outer_range.start + 20
    slots[inner_at] = outer_rbp
    slots[inner_at - 1] = WasmTestDescriptor(inner_idx)
    slots[outer_at + 1] = outer_range.start + 4
    slots[outer_at] = entry
    slots[outer_at - 1] = WasmTestDescriptor(outer_idx)
    slots[outer_at - 2] = root1_before
    slots[outer_at - 3] = root2_before
    slots[outer_at - 4] = untagged_sentinel
    slots[entry_at + 5] = entry

    var c := cx.NewCx()
    c.entry_top = Trunc[uint](entry)
    c.exit_fp = Trunc[uint](inner_rbp)
    c.exit_pc = Trunc[uint](inner_range.start + 12)

    var snapped := List[u64].New(sys.arena)
    Assert(try SnapshotLiveNativeRoots(&c, &table, &prov, mut snapped))
    Assert(snapped.Items().Len() == 2)
    Assert(snapped.Items()[0] == root1_before && snapped.Items()[1] == root2_before)

    relocated := [u64(root1_after), u64(root2_after)]
    try WriteBackLiveNativeRoots(&c, &table, &prov, relocated[..])
    Assert(slots[outer_at - 2] == root1_after)
    Assert(slots[outer_at - 3] == root2_after)
    Assert(slots[outer_at - 4] == untagged_sentinel)
    Assert(slots[outer_at - 1] == WasmTestDescriptor(outer_idx))
    Assert(slots[inner_at - 1] == WasmTestDescriptor(inner_idx))
}

test "FrameKindWasm: mismatched CodeKind, descriptor, or safepoint fails integrity" (sys: &System) {
    var cs := vm.CodeSpace.New(1).Must()
    defer cs.Release()
    var table := try trusted.CodeTable.New(256, 16)
    defer table.Release()
    var g := cs.Lock()
    chunk := g.NewChunk().Must().chunk
    g.Unlock()
    base := chunk.Base()

    wasm_idx := try table.AllocCodeObject(trusted.CodeKindWasmFn, base + 0x100)
    helios_idx := try table.AllocCodeObject(trusted.CodeKindHeliosFn, base + 0x200)
    glint_idx := try table.AllocCodeObject(trusted.CodeKindGlintFn, base + 0x300)
    moved_idx := try table.AllocCodeObject(trusted.CodeKindWasmFn, base + 0x408)

    wasm_range := vm.CodeRange(start: base + 0x100, end: base + 0x200, code_index: wasm_idx, cluster_id: 11)
    helios_range := vm.CodeRange(start: base + 0x200, end: base + 0x300, code_index: helios_idx, cluster_id: 11)
    glint_range := vm.CodeRange(start: base + 0x300, end: base + 0x400, code_index: glint_idx, cluster_id: 11)
    moved_range := vm.CodeRange(start: base + 0x400, end: base + 0x500, code_index: moved_idx, cluster_id: 11)

    Assert(WasmPublish4(&cs, [wasm_range, helios_range, glint_range, moved_range]))

    var storage: [96]word.Value = [0; 96]
    align := Trunc[int]((HeliosTestAddress(&storage[0]) >> 3) & 1)
    var slots := mut storage[align..align + 94]
    frame_at := 20
    entry_at := frame_at + 6
    rbp := HeliosTestAddress(&slots[frame_at])
    entry := HeliosTestAddress(&slots[entry_at])
    slots[frame_at] = entry
    slots[frame_at + 1] = wasm_range.start + 4
    slots[entry_at + 5] = entry

    var c := cx.NewCx()
    c.entry_top = Trunc[uint](entry)
    c.exit_fp = Trunc[uint](rbp)

    var out := List[u64].New(sys.arena)
    empty_maps: [0]LiveNativeFrameMap = []
    empty_prov := SliceNativeMapProvider(maps: empty_maps[..])

    // 1. Mismatched CodeKind (HeliosFn / GlintFn) with FrameKindWasm descriptor fails on 0-root path.
    slots[frame_at - 1] = WasmTestDescriptor(helios_idx)
    c.exit_pc = Trunc[uint](helios_range.start + 12)
    Assert(WasmSnapshotFails(&c, &table, &empty_prov, mut out))

    slots[frame_at - 1] = WasmTestDescriptor(glint_idx)
    c.exit_pc = Trunc[uint](glint_range.start + 12)
    Assert(WasmSnapshotFails(&c, &table, &empty_prov, mut out))

    // 2. Mismatched EntryAddr fails on 0-root path.
    slots[frame_at - 1] = WasmTestDescriptor(moved_idx)
    c.exit_pc = Trunc[uint](moved_range.start + 12)
    Assert(WasmSnapshotFails(&c, &table, &empty_prov, mut out))

    // 3. Mismatched CodeKind also fails on mapped-root path.
    smap_words: [5]u32 = [1, 12, 3, 1, EncodeMapSlot(-16, true).Must()]
    bad_map := StageVariableStackMap(&table, helios_range, FrameKindWasm, smap_words[..]).Must()
    bad_maps := [bad_map]
    bad_prov := SliceNativeMapProvider(maps: bad_maps[..])
    slots[frame_at - 1] = WasmTestDescriptor(helios_idx)
    c.exit_pc = Trunc[uint](helios_range.start + 12)
    Assert(WasmSnapshotFails(&c, &table, &bad_prov, mut out))

    // 4. Valid Wasm code object: corrupted upper descriptor bits, wrong code_index, or bad safepoint PC fail.
    good_map := StageVariableStackMap(&table, wasm_range, FrameKindWasm, smap_words[..]).Must()
    good_maps := [good_map]
    good_prov := SliceNativeMapProvider(maps: good_maps[..])

    slots[frame_at - 1] = WasmTestDescriptor(wasm_idx) | (u64(1) << 32)
    c.exit_pc = Trunc[uint](wasm_range.start + 12)
    Assert(WasmSnapshotFails(&c, &table, &empty_prov, mut out))
    Assert(WasmSnapshotFails(&c, &table, &good_prov, mut out))

    slots[frame_at - 1] = WasmTestDescriptor(moved_idx)
    Assert(WasmSnapshotFails(&c, &table, &empty_prov, mut out))

    slots[frame_at - 1] = WasmTestDescriptor(wasm_idx)
    c.exit_pc = Trunc[uint](wasm_range.start + 16) // undeclared safepoint PC in good_map
    Assert(WasmSnapshotFails(&c, &table, &good_prov, mut out))

    // 5. Freed Wasm CodeTable entry fails cleanly on both 0-root and mapped-root paths.
    Assert(table.FreeEntry(wasm_idx))
    freed_map := StageVariableStackMap(&table, wasm_range, FrameKindWasm, smap_words[..]).Must()
    freed_maps := [freed_map]
    freed_prov := SliceNativeMapProvider(maps: freed_maps[..])
    c.exit_pc = Trunc[uint](wasm_range.start + 12)
    Assert(WasmSnapshotFails(&c, &table, &empty_prov, mut out))
    Assert(WasmSnapshotFails(&c, &table, &freed_prov, mut out))
}
