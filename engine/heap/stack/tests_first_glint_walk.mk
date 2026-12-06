// Why: verifies pairing between VM native markers and live entry records plus bounds checking for `FirstGlintEntryEnv`.
// What: tests for `CheckFirstGlintStack` and `FirstGlintEntryEnv`.
// How: builds synthetic `CodeSpace`, `CodeTable`, `VmStack`, and stack-allocated Win64 entry records to test valid walks and forged/out-of-bounds rejection.

import cx
import oct_platform.vm
import std.raw
import trusted

GlintTestAddress(w: &u64): u64 {
    return u64(raw.Addr(raw.Of(w)))
}

test "first Glint walk pairs native markers with live entry records and checks their exact empty maps" {
    cs := vm.CodeSpace.New(1).Must()
    defer cs.Release()
    var ct := trusted.CodeTable.New(256, 16).Must()
    defer ct.Release()
    var st := VmStack.New(131_072, 65_536).Must()
    defer st.Release()
    f := ct.AllocRayFunction(0, 1).Must()
    var g := cs.Lock()
    chunk := g.NewChunk().Must().chunk
    g.Unlock()
    base := chunk.Base()
    ray := vm.CodeRange(start: base, end: base + 80, code_index: ct.AllocCodeObject(trusted.CodeKindSharedStubs, base).Must(), cluster_id: 13)
    glint := vm.CodeRange(start: base + 80, end: base + 160,
        code_index: ct.AllocCodeObject(trusted.CodeKindGlintFn, base + 80).Must(), cluster_id: 13)
    maps: [10]u32 = [4, 2, 4, 6, 8, 9, 9, 9, 9, 0]
    var frames := FirstGlintFrames(glint: glint, ray: ray, glint_maps: maps, ray_maps: maps)
    var c := cx.NewCx()
    c.vm_base = Trunc[uint](st.Base())

    // Frame headers and records occupy the running task's stack. The inner activation has two frames;
    // the outer's distinct first PC is found only through the exit pair saved in the inner record.
    var storage: [110]u64 = [0; 110]
    start := Trunc[int]((GlintTestAddress(&storage[0]) >> 3) & 1)
    var native := mut storage[start..]
    ray_fp := GlintTestAddress(&native[2])
    glint_fp := GlintTestAddress(&native[6])
    inner := GlintTestAddress(&native[12])
    outer_fp := GlintTestAddress(&native[56])
    outer := GlintTestAddress(&native[62])
    ray_desc := (u64(4) << 28) | u64(ray.code_index)
    glint_desc := (u64(1) << 28) | u64(glint.code_index)
    native[1] = ray_desc
    native[2] = glint_fp
    native[3] = glint.start + 4
    native[5] = glint_desc
    native[6] = inner
    native[13] = outer
    native[14] = outer_fp
    native[15] = glint.start + 6
    native[17] = inner
    native[55] = glint_desc
    native[56] = outer
    native[67] = outer

    _ = PushTestMarker(mut st, mut c, outer)
    outer_lumen := PushTestFrame(mut st, mut c, f, 0, 1, 0, false)
    native[62] = c.vm_sp
    inner_marker := PushTestMarker(mut st, mut c, inner)
    _ = PushTestFrame(mut st, mut c, f, 0, 1, 0, true)
    native[12] = c.vm_sp
    c.entry_top = Trunc[uint](inner)
    c.exit_fp = Trunc[uint](ray_fp)
    c.exit_pc = Trunc[uint](ray.start + 2)

    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    // A range lookup alone cannot establish code ownership.
    wrong := vm.CodeRange(start: ray.start, end: ray.end, code_index: ray.code_index, cluster_id: 14)
    Assert(GlintTestPublish(&cs, [wrong, glint]))
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    short := vm.CodeRange(start: ray.start, end: ray.end - 1, code_index: ray.code_index, cluster_id: ray.cluster_id)
    Assert(GlintTestPublish(&cs, [short, glint]))
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    alias := vm.CodeRange(start: ray.start, end: ray.end,
        code_index: ray.code_index + ct.CommittedLen(), cluster_id: ray.cluster_id)
    Assert(GlintTestPublish(&cs, [alias, glint]))
    frames.ray = alias
    native[1] = (u64(4) << 28) | u64(alias.code_index)
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    frames.ray = ray
    native[1] = ray_desc
    Assert(GlintTestPublish(&cs, [ray, glint]))
    Assert(FirstGlintCheck(&c, mut st, &ct, &frames))
    var single := c
    single.vm_sp = native[62]
    single.lumen_fp = outer_lumen
    single.entry_top = Trunc[uint](outer)
    single.exit_fp = Trunc[uint](outer_fp)
    single.exit_pc = Trunc[uint](glint.start + 6)
    walked := CheckFirstGlintStack(&single, mut st, &ct, &frames).Must()
    Assert(walked.activations == 1 && walked.frames == 1)
    if Target.os == Os.Windows && Target.arch == Arch.X64 {
        env_addr := GlintTestAddress(&native[104])
        native[68] = env_addr
        native[57] = glint.start + 6
        single.vm_limit = st.CommittedBytes()
        single.js_depth = 1
        single.js_depth_limit = 8
        st.WriteFrameCell(outer_lumen, CellCodeRecord, EncodeLumenCodeCell(f, true))
        Assert(ReadDirectWin64Exit(&single, &st, env_addr, 16, f, 0, 1, true).Must().descriptor == glint_desc)
        Assert(ReadDirectWin64Exit(&single, &st, env_addr, 16, f, 0, 1, true).Must().route_pc == glint.start + 6)
        Assert(ReadDirectWin64Exit(&single, &st, env_addr + 8, 16, f, 0, 1, true).IsNone())
        Assert(ReadDirectWin64Exit(&single, &st, env_addr, 0xFFFF_FFFF_FFFF_FFFF, f, 0, 1, true).IsNone())
        Assert(ReadDirectWin64Exit(&single, &st, env_addr, 16, f + 1, 0, 1, true).IsNone())
        Assert(ReadDirectWin64Exit(&single, &st, env_addr, 16, f, 0, 2, true).IsNone())
        st.WriteFrameCell(0, CellReturnState, inner)
        Assert(ReadDirectWin64Exit(&single, &st, env_addr, 16, f, 0, 1, true).IsNone())
        st.WriteFrameCell(0, CellReturnState, outer)
        native[56] = inner
        Assert(ReadDirectWin64Exit(&single, &st, env_addr, 16, f, 0, 1, true).IsNone())
        native[56] = outer
        native[65] = glint.start + 6
        Assert(ReadDirectWin64Exit(&single, &st, env_addr, 16, f, 0, 1, true).IsNone())
        native[65] = 0
        single.exit_fp = Trunc[uint](outer_fp + 8)
        Assert(ReadDirectWin64Exit(&single, &st, env_addr, 16, f, 0, 1, true).IsNone())
        single.exit_fp = Trunc[uint](outer_fp)
        single.realm = 8
        Assert(ReadDirectWin64Exit(&single, &st, env_addr, 16, f, 0, 1, true).IsNone())
        st.WriteFrameCell(outer_lumen, CellCodeRecord, EncodeLumenCodeCell(f, false))
    }
    st.WriteFrameCell(inner_marker, CellReturnState, outer)
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    st.WriteFrameCell(inner_marker, CellReturnState, inner)
    st.WriteFrameCell(inner_marker, CellCodeRecord, EncodeNativeMarkerCell() | 1)
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    st.WriteFrameCell(inner_marker, CellCodeRecord, EncodeNativeMarkerCell())
    st.WriteFrameCell(0, CellCallerVmSp, outer_lumen)
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    st.WriteFrameCell(0, CellCallerVmSp, 0)
    native[12] = c.vm_sp - 8
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    native[12] = c.vm_sp
    var bad_c := c
    bad_c.vm_sp = st.CommittedBytes() + 8
    Assert(!FirstGlintCheck(&bad_c, mut st, &ct, &frames))
    bad_c = c
    bad_c.vm_base += 8
    Assert(!FirstGlintCheck(&bad_c, mut st, &ct, &frames))

    // Same range with a non-safepoint return pc, a non-empty map, or an index into the table's PC words.
    c.exit_pc = Trunc[uint](ray.start + 3)
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    c.exit_pc = Trunc[uint](ray.start + 2)
    frames.ray_maps[9] = 1
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    frames.ray_maps[9] = 0
    frames.ray_maps[5] = 3
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    frames.ray_maps[5] = 9
    native[15] = glint.start + 7
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    native[15] = glint.start + 6

    for bad in [u64(0), 0x1000, ray_fp + 4, inner, outer, 0xFFFF_FFFF_FFFF_FFF8] {
        c.exit_fp = Trunc[uint](bad)
        Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    }
    c.exit_fp = Trunc[uint](ray_fp)
    native[1] = ray_desc | (1 << 32)
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    native[1] = glint_desc
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    native[1] = ray_desc
    for bad in [ray_fp, ray_fp + 8, 0x1000, inner - 8, inner + 8, 0xFFFF_FFFF_FFFF_FFF8] {
        native[2] = bad
        Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    }
    native[2] = glint_fp
    native[6] = ray_fp
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    native[6] = inner
    // A complete header that links to the right entry from the wrong Win64 call distance.
    native[7] = glint_desc
    native[8] = inner
    native[2] = glint_fp + 16
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    native[2] = glint_fp
    native[17] = inner + 8
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    native[17] = inner
    native[13] = inner
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    native[13] = outer
    native[65] = glint.start + 6
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
    native[65] = 0
    Assert(FirstGlintCheck(&c, mut st, &ct, &frames))

    // A stale canonical range remains insufficient when its trusted object disappears.
    Assert(ct.FreeEntry(glint.code_index))
    Assert(!FirstGlintCheck(&c, mut st, &ct, &frames))
}

test "first Glint walk bounds the route-3 record and caller Env before the shim reborrows it" {
    var storage: [48]u64 = [0; 48]
    start := Trunc[int]((GlintTestAddress(&storage[0]) >> 3) & 1)
    var native := mut storage[start..]
    entry := GlintTestAddress(&native[0])
    env := GlintTestAddress(&native[42])
    native[5] = entry
    native[6] = env
    Assert(FirstGlintEntryEnv(entry, 16) == Trunc[uint](env))
    Assert(FirstGlintEntryEnv(entry, 0) == 0)
    Assert(FirstGlintEntryEnv(entry, 0xFFFF_FFFF_FFFF_FFFF) == 0)
    Assert(FirstGlintEntryEnv(0x1000, 16) == 0)
    for bad in [u64(0), entry + 288, env + 4, 0xFFFF_FFFF_FFFF_FFF8] {
        native[6] = bad
        Assert(FirstGlintEntryEnv(entry, 16) == 0)
    }
    // An 8-aligned prefix with its own self-link still is not a route-3 entry record.
    native[6] = entry + 8
    native[7] = env
    Assert(FirstGlintEntryEnv(entry + 8, 16) == 0)
    Assert(FirstGlintEntryEnv(entry, 16) == 0)
}

GlintTestPublish(cs: &vm.CodeSpace, ranges: [2]vm.CodeRange): bool {
    var g := cs.Lock()
    defer g.Unlock()
    snap := vm.CodeMapSnapshot.Of(ranges[..]) else { return false }
    _ = g.Publish(&snap) else { return false }
    return true
}

FirstGlintCheck(c: &cx.Cx, st: mut VmStack, ct: &trusted.CodeTable, frames: &FirstGlintFrames): bool {
    counts := CheckFirstGlintStack(c, st, ct, frames) else { return false }
    return counts.activations == 2 && counts.frames == 2
}
