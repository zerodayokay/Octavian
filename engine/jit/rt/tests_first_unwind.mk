// Why: First-install Win64 unwind prefix builders need tests verifying frame-extent matching, cold-path chaining, and SharedStubs row separation.
// What: Tests for FirstUnwindPrimaryFrame, FirstUnwindChainedFrame, and FirstUnwindAdapterRows.
// How: Checks UNW_FLAG_CHAININFO encoding, RVA bounds against region extents, and separate primary vs route-3 rows.

import layout
import oct_platform.vm
import masm
import masm_x64

test "L-450 Win64 unwind prefixes describe only the emitted primary frame and standalone route-3 extents" (sys: &System) {
    var js := masm_x64.Asm.New(sys.arena)
    var frame := masm.Frame.New(layout.FrameKindGlint)
    frame.Prologue(mut js, 1, masm.GlintFrameSize(0))
    prologue_end := js.enc.Offset()
    frame.Tail(mut js)
    try js.enc.Finish()
    var entry := masm_x64.Asm.New(sys.arena)
    entry_ends := masm.Frame.EntryRouteWin64Unwind(mut entry)
    try entry.enc.Finish()

    js_ends := frame.Win64Unwind()
    // Read the finalized forward branches. For this small frame, the fixed allocation is sub rsp, imm8.
    allocation_at := js_ends.allocation - 4
    js_code := js.enc.Bytes()
    Assert(UnwTestEqual(js_code[allocation_at..js_ends.allocation - 1], b"\x48\x83\xec"))
    js_primary := FirstUnwindTestJccTarget(js_code, allocation_at, 0x82).Must()
    js_depth := FirstUnwindTestJccTarget(js_code, prologue_end, 0x87).Must()
    Assert(prologue_end < js_primary && js_primary < js_depth && js_depth < js.enc.CodeLen())
    Assert(js_code[js_primary - 1] == 0xC3)
    entry_len := entry.enc.CodeLen()
    js_start := Trunc[u32](4096 + FirstUnwindPrefixBytes)
    entry_start := Trunc[u32](8192 + FirstUnwindPrefixBytes)
    js_plan := FirstUnwindPrimaryFrame(65536, js_start, js_primary, js_ends) else {
        Assert(false)
        return
    }
    entry_plan := FirstUnwindEntry(65536, entry_start, entry_len, entry_ends) else {
        Assert(false)
        return
    }
    js_template := BuildFrameUnwind(js_ends) else {
        Assert(false)
        return
    }
    entry_template := BuildEntryUnwind(entry_ends) else {
        Assert(false)
        return
    }
    base: u64 = 0x1_0000_0000
    ranges := [
        vm.CodeRange(start: base + u64(js_start), end: base + u64(js_start) + Trunc[u64](js_primary), code_index: 7, cluster_id: 1),
        vm.CodeRange(start: base + u64(entry_start), end: base + u64(entry_start) + Trunc[u64](entry_len), code_index: 8, cluster_id: 1),
    ]
    snapshot := vm.CodeMapSnapshot.Of(ranges[..]) else {
        Assert(false)
        return
    }
    for item in [(plan: &js_plan, info: &js_template, index: 0), (plan: &entry_plan, info: &entry_template, index: 1)] {
        range := ranges[item.index]
        start := range.start
        end := range.end
        row_bytes := UnwRuntimeFunctionBytes
        row := item.plan.prefix[0..row_bytes]
        at := start - Trunc[u64](FirstUnwindPrefixBytes)
        Assert(FirstUnwindTestRva(row[0..4]) == Trunc[u32](start - base))
        Assert(FirstUnwindTestRva(row[4..8]) == Trunc[u32](end - base))
        Assert(FirstUnwindTestRva(row[8..row_bytes]) == Trunc[u32](at - base + Trunc[u64](row_bytes)))
        info := item.info.Bytes()
        Assert(UnwTestEqual(item.plan.prefix[row_bytes..row_bytes + info.Len()], info))
        for byte in item.plan.prefix[row_bytes + info.Len()..] {
            Assert(byte == 0)
        }
        for pc in start..end {
            found := snapshot.Lookup(pc) else {
                Assert(false)
                return
            }
            addr := item.plan.RowAddress(base, found, pc) else {
                Assert(false)
                return
            }
            Assert(addr == at)
        }
        Assert(snapshot.Lookup(start - 1).IsNone() && snapshot.Lookup(end).IsNone())
        Assert(item.plan.RowAddress(base, range, start - 1).IsNone())
        Assert(item.plan.RowAddress(base, range, end).IsNone())
        shortened := vm.CodeRange(start: start, end: end - 1, code_index: range.code_index, cluster_id: range.cluster_id)
        Assert(item.plan.RowAddress(base, shortened, start).IsNone())
        interior := vm.CodeRange(start: start + 4, end: end, code_index: range.code_index, cluster_id: range.cluster_id)
        Assert(item.plan.RowAddress(base, interior, start + 4).IsNone())
        misaligned := vm.CodeRange(start: start + 1, end: end + 1, code_index: range.code_index, cluster_id: range.cluster_id)
        Assert(item.plan.RowAddress(base + 1, misaligned, misaligned.start).IsNone())
        top_base: u64 = 0xFFFF_FFFF_FFFF_0004
        top := vm.CodeRange(start: top_base + (start - base), end: top_base + (end - base), code_index: range.code_index, cluster_id: range.cluster_id)
        Assert(item.plan.RowAddress(top_base, top, top.start).IsNone())
        relative := vm.CodeRange(start: start - base, end: end - base, code_index: range.code_index, cluster_id: range.cluster_id)
        Assert(item.plan.RowAddress(0, relative, relative.start).IsNone())
    }

    js_end := ranges[0].start + Trunc[u64](js.enc.CodeLen())
    depth := ranges[0].start + Trunc[u64](js_depth)
    all_js := vm.CodeRange(start: ranges[0].start, end: js_end, code_index: 7, cluster_id: 1)
    Assert(js_plan.RowAddress(base, all_js, all_js.start).IsNone())
    for cold in [
        vm.CodeRange(start: ranges[0].end, end: depth, code_index: 7, cluster_id: 1),
        vm.CodeRange(start: depth, end: js_end, code_index: 7, cluster_id: 1),
    ] {
        Assert(js_plan.RowAddress(base, cold, cold.start).IsNone())
        Assert(js_plan.RowAddress(base, cold, cold.end - 1).IsNone())
    }
    shared := try BuildAdapterStubs(sys.arena)
    shared_start := ranges[1].start - u64(shared.stubs[SharedEntryStubId])
    shared_range := vm.CodeRange(start: shared_start, end: shared_start + Trunc[u64](shared.code.Len()), code_index: 9, cluster_id: 1)
    Assert(shared_range.start < ranges[1].start && ranges[1].start < shared_range.end)
    Assert(entry_plan.RowAddress(base, shared_range, ranges[1].start).IsNone())
    for i in 0..int(SharedEntryStubId) {
        adapter := vm.CodeRange(start: shared_start + u64(shared.stubs[i]), end: shared_start + u64(shared.stubs[i + 1]),
            code_index: shared_range.code_index, cluster_id: shared_range.cluster_id)
        Assert(entry_plan.RowAddress(base, shared_range, adapter.start).IsNone())
        Assert(entry_plan.RowAddress(base, adapter, adapter.start).IsNone())
    }

    Assert(FirstUnwindPrimaryFrame(65536, 92, js_primary, js_ends).IsNone())
    Assert(FirstUnwindPrimaryFrame(65536, 4097, js_primary, js_ends).IsNone())
    Assert(FirstUnwindPrimaryFrame(65536, 4096, -1, js_ends).IsNone())
    Assert(FirstUnwindPrimaryFrame(65536, 4096, 0x1_0000_0000, js_ends).IsNone())
    Assert(FirstUnwindPrimaryFrame(65536, 4096, 61441, js_ends).IsNone())
    Assert(FirstUnwindPrimaryFrame(65536, 4096, js_ends.allocation, js_ends).IsNone())
    Assert(FirstUnwindPrimaryFrame(65536, 65537, js_primary, js_ends).IsNone())
    Assert(!FirstUnwindPrimaryFrame(65536, 96, 65440, js_ends).IsNone())
    Assert(FirstUnwindEntry(65536, 8192, entry_ends.xmm[9], entry_ends).IsNone())
}

FirstUnwindTestJccTarget(bytes: []u8, after: int, opcode: u8): ?int {
    if after < 6 || after > bytes.Len() || bytes[after - 6] != 0x0F || bytes[after - 5] != opcode {
        return none
    }
    return some(after + int(FirstUnwindTestRva(bytes[after - 4..after])))
}

FirstUnwindTestRva(bytes: []u8): u32 {
    return u32(bytes[0]) | (u32(bytes[1]) << 8) | (u32(bytes[2]) << 16) | (u32(bytes[3]) << 24)
}

test "L-450 same-region SharedStubs prefix serializes separate EnterRay primary and route-3 rows" (sys: &System) {
    staged := try StageFirstAdapterStubs(sys.arena)
    start: u32 = 4096
    end := start + Trunc[u32](staged.entry_end)
    plan := FirstUnwindAdapterRows(end, start, &staged).Must()
    Assert(plan.prefix_at + Trunc[u32](2 * FirstUnwindPrefixBytes) == start)
    ray := plan.prefix[0][..]
    entry := plan.prefix[1][..]
    Assert(FirstUnwindTestRva(ray[0..4]) == start)
    Assert(FirstUnwindTestRva(ray[4..8]) == start + Trunc[u32](staged.ray.cold.limit_start))
    Assert(FirstUnwindTestRva(ray[8..12]) == plan.prefix_at + 12)
    Assert(FirstUnwindTestRva(entry[0..4]) == start + Trunc[u32](staged.entry_start))
    Assert(FirstUnwindTestRva(entry[4..8]) == end)
    Assert(FirstUnwindTestRva(entry[8..12]) == plan.prefix_at + Trunc[u32](FirstUnwindPrefixBytes) + 12)
    ray_template := BuildFrameUnwind(staged.ray.primary).Must()
    entry_template := BuildEntryUnwind(staged.entry).Must()
    Assert(UnwTestEqual(ray[12..12 + ray_template.Bytes().Len()], ray_template.Bytes()))
    Assert(UnwTestEqual(entry[12..12 + entry_template.Bytes().Len()], entry_template.Bytes()))
    Assert(FirstUnwindAdapterRows(end - 1, start, &staged).IsNone())
    Assert(FirstUnwindAdapterRows(end, start - 1, &staged).IsNone())
    Assert(FirstUnwindAdapterRows(end, Trunc[u32](2 * FirstUnwindPrefixBytes - 4), &staged).IsNone())
    Assert(FirstUnwindAdapterRows(0xFFFF_FFFF, 0xFFFF_FFFC, &staged).IsNone())
    var altered := staged
    altered.entry_start -= 1
    Assert(FirstUnwindAdapterRows(end, start, &altered).IsNone())
    altered.entry_start += 1
    altered.entry_end -= 1
    Assert(FirstUnwindAdapterRows(end, start, &altered).IsNone())
    altered.entry_end += 1
    altered.ray.cold.limit_start = altered.ray.end
    Assert(FirstUnwindAdapterRows(end, start, &altered).IsNone())
}
