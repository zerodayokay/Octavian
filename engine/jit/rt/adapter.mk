// Why: JIT entry and exit require position-independent shared adapter stubs bridging Ray, native builtins, and x86-64 JIT frames.
// What: BuildAdapterStubs and staged/live adapter verification helpers assembling EnterRay, EnterNative, and EntryRoute stubs in SharedStubId order.
// How: Emits machine code via masm_x64, verifies prologue/epilogue and relocation layouts against masm unwind descriptors, and separates staged and live adapter shapes.

import layout
import oct_exec.runtime
import masm
import masm_x64

/// Assembles the runtime-entry adapters and shared route-3 entry in frozen SharedStubId order.
/// This image is for staged install and decoding. Live entry requires per-copy descriptors and stack maps,
/// checked publication and the platform registration gate.
export BuildAdapterStubs(a: &Arena): layout.CompileError!SharedStubsImage from a {
    var code := masm_x64.Asm.New(a)
    ray := AdpEmit(mut code, masm.ShimId.RunRay, masm.ShimAbi.Win64)
    native := AdpEmit(mut code, masm.ShimId.CallNative, masm.ShimAbi.Win64)
    entry := EmitEntryStub(mut code)
    try code.enc.Finish()
    return try AdpImage(a, &code, [ray, native, entry])
}

// The staged image reaches EnterRay and the shared route-3 entry; EnterNative retains its frozen slot.
view struct FirstAdapterStubs {
    image: SharedStubsImage
    ray: masm.EnterRayUnwind
    entry_start: int
    entry_end: int
    entry: masm.EntryUnwind
    // Native spill-map offsets relative to the SharedStubs image; all four PCs share the empty slot map.
    ray_maps: [10]u32
}

// The one-shot bundles and their witnesses are Win64 (`.pdata`); the live tier stages its host's ABI.
StageFirstAdapterStubs(a: &Arena): layout.CompileError!FirstAdapterStubs from a {
    return try StageAdapterStubsFor(a, masm.ShimAbi.Win64)
}

// Stages EnterRay, EnterNative's frozen slot and the full route-3 entry for `abi`. Under SysV the entry is
// `Frame.EntryRouteSysVUnwind`, checked for its `.eh_frame` FDE in place of the Win64 template.
StageAdapterStubsFor(a: &Arena, abi: masm.ShimAbi): layout.CompileError!FirstAdapterStubs from a {
    var code := masm_x64.Asm.New(a)
    ray_sites := masm.Frame.EmitEnterRayWithUnwind(mut code, abi)
    native := AdpEmit(mut code, masm.ShimId.CallNative, abi)
    entry := code.enc.NewLabel()
    code.enc.Bind(entry)
    entry_ends := if abi == masm.ShimAbi.Win64 {
        masm.Frame.EntryRouteWin64Unwind(mut code)
    } else {
        masm.Frame.EntryRouteSysVUnwind(mut code)
    }
    try code.enc.Finish()
    ray := ray_sites.Resolve(&code) else { fail layout.CompileError.Internal() }
    native_start := code.enc.LabelOffset(native) else { fail layout.CompileError.Internal() }
    entry_start := code.enc.LabelOffset(entry) else { fail layout.CompileError.Internal() }
    entry_end := code.enc.CodeLen()
    if ray.start != 0 || ray.end != native_start || ray.end >= entry_start ||
        entry_start >= entry_end || entry_end != code.enc.Bytes().Len() ||
        entry_ends.call_return <= 0 || entry_ends.call_return >= entry_end - entry_start ||
        !AdpEntryUnwindOk(entry_ends, abi, true) || !AdpVerifyRay(code.enc.Bytes(), code.enc.Relocs(), &ray) {
        fail layout.CompileError.Verify()
    }
    image := try AdpImage(a, &code, [ray_sites.start, native, entry])
    pcs := ray.shim_return_pcs
    ray_maps: [10]u32 = [4, Trunc[u32](pcs[0]), Trunc[u32](pcs[1]), Trunc[u32](pcs[2]), Trunc[u32](pcs[3]), 9, 9, 9, 9, 0]
    return FirstAdapterStubs(image: image, ray: ray, entry_start: entry_start, entry_end: entry_end,
        entry: entry_ends, ray_maps: ray_maps)
}

// Live cluster adapter stubs: EnterRay, standalone EnterNative (with Epilogue decrementing js_depth, `O16`),
// full EntryRoute (Helios), and lightweight GPR-only EntryRoute (Glint / OSR; `O11`). Under SysV both entry
// slots hold the one SysV route, since SysV has no callee-saved XMM.
view struct LiveAdapterStubs {
    first: FirstAdapterStubs
    native_bytes: []u8
    native_relocs: []masm_x64.Reloc
    native: masm.EnterRayUnwind
    native_maps: [10]u32
    gpr_entry_bytes: []u8
    gpr_entry: masm.EntryUnwind
}

StageLiveAdapterStubs(a: &Arena, abi: masm.ShimAbi): layout.CompileError!LiveAdapterStubs from a {
    first := try StageAdapterStubsFor(a, abi)
    var nat_code := masm_x64.Asm.New(a)
    nat_sites := masm.Frame.EmitEnterNativeWithUnwind(mut nat_code, abi)
    try nat_code.enc.Finish()
    nat_uw := nat_sites.Resolve(&nat_code) else { fail layout.CompileError.Internal() }
    if nat_uw.start != 0 || nat_uw.end != nat_code.enc.Bytes().Len() ||
        !AdpVerifyAdapter(nat_code.enc.Bytes(), nat_code.enc.Relocs(), &nat_uw, true) {
        fail layout.CompileError.Verify()
    }
    var nat_bytes := List[u8].New(a)
    nat_bytes.Extend(nat_code.enc.Bytes()) else { fail layout.CompileError.Internal() }
    var nat_relocs := a.Slice[masm_x64.Reloc](nat_code.enc.Relocs().Len()) else { fail layout.CompileError.Internal() }
    nat_relocs.CopyFrom(nat_code.enc.Relocs())
    npcs := nat_uw.shim_return_pcs
    nat_maps: [10]u32 = [4, Trunc[u32](npcs[0]), Trunc[u32](npcs[1]), Trunc[u32](npcs[2]), Trunc[u32](npcs[3]), 9, 9, 9, 9, 0]

    var gpr_code := masm_x64.Asm.New(a)
    gpr_ends := if abi == masm.ShimAbi.Win64 {
        masm.Frame.EntryRouteGprOnlyWin64Unwind(mut gpr_code)
    } else {
        masm.Frame.EntryRouteSysVUnwind(mut gpr_code)
    }
    try gpr_code.enc.Finish()
    gpr_len := gpr_code.enc.CodeLen()
    if gpr_len <= 0 || gpr_len != gpr_code.enc.Bytes().Len() ||
        gpr_ends.call_return <= 0 || gpr_ends.call_return >= gpr_len ||
        !AdpEntryUnwindOk(gpr_ends, abi, false) {
        fail layout.CompileError.Verify()
    }
    var buf := List[u8].New(a)
    buf.Extend(gpr_code.enc.Bytes()) else { fail layout.CompileError.Internal() }
    return LiveAdapterStubs(
        first: first,
        native_bytes: nat_bytes.Done()[..],
        native_relocs: nat_relocs[..],
        native: nat_uw,
        native_maps: nat_maps,
        gpr_entry_bytes: buf.Done()[..],
        gpr_entry: gpr_ends,
    )
}

// Win64 checks the entry's `.pdata` template (full or GPR-only); SysV checks the shape its `.eh_frame` FDE encodes.
AdpEntryUnwindOk(ends: masm.EntryUnwind, abi: masm.ShimAbi, full: bool): bool {
    if abi != masm.ShimAbi.Win64 {
        return EhEntrySysVOk(ends)
    }
    return if full { BuildEntryUnwind(ends).IsSome() } else { BuildEntryGprOnlyUnwind(ends).IsSome() }
}

AdpImage(a: &Arena, code: &masm_x64.Asm, labels: [3]masm_x64.Label): layout.CompileError!SharedStubsImage from a {
    var offsets := List[u32].New(a)
    for label in labels {
        off := code.enc.LabelOffset(label) else { fail layout.CompileError.Internal() }
        offsets.Push(Trunc[u32](off)) else { fail layout.CompileError.Internal() }
    }
    var relocs := a.Slice[masm_x64.Reloc](code.enc.Relocs().Len()) else { fail layout.CompileError.Internal() }
    relocs.CopyFrom(code.enc.Relocs())
    var bytes := List[u8].New(a)
    bytes.Extend(code.enc.Bytes()) else { fail layout.CompileError.Internal() }
    return SharedStubsImage(code: bytes.Done()[..], relocs: relocs[..], stubs: offsets.Done()[..])
}

AdpVerifyRay(bytes: []u8, relocs: []masm_x64.Reloc, ray: &masm.EnterRayUnwind): bool {
    return AdpVerifyAdapter(bytes, relocs, ray, false)
}

AdpVerifyAdapter(bytes: []u8, relocs: []masm_x64.Reloc, ray: &masm.EnterRayUnwind, is_native: bool): bool {
    primary := ray.primary
    cold := ray.cold
    pcs := ray.shim_return_pcs
    if ray.start != 0 || ray.end > bytes.Len() || primary.stack_bytes != masm.ShimShadowBytes + layout.FrameWordBytes ||
        primary.push_rbp != 1 || primary.set_rbp != 4 || primary.descriptor != 9 || BuildFrameUnwind(primary).IsNone() ||
        primary.allocation >= pcs[0] || pcs[0] >= cold.limit_start ||
        cold.limit_start >= cold.limit_allocated || cold.limit_allocated >= pcs[1] ||
        pcs[1] >= cold.limit_restored || cold.limit_restored >= cold.limit_range ||
        cold.limit_range >= cold.limit_leave || cold.limit_leave != pcs[2] ||
        cold.limit_leave >= cold.depth_start || cold.limit_step != cold.depth_start ||
        cold.depth_start >= cold.depth_allocated || cold.depth_allocated >= cold.depth_leave ||
        cold.depth_leave != pcs[3] || cold.depth_leave >= ray.end ||
        cold.limit_stack_bytes != masm.ShimShadowBytes + layout.FrameWordBytes ||
        cold.depth_stack_bytes != masm.ShimShadowBytes {
        return false
    }
    resume := primary.allocation - 4
    rejoin := bytes[cold.limit_restored..cold.limit_range]
    rejoin_ok := (rejoin.Len() == 2 && rejoin[0] == 0xEB && cold.limit_range + int(Trunc[i8](rejoin[1])) == resume) ||
        (rejoin.Len() == 5 && rejoin[0] == 0xE9 && cold.limit_range + int(Trunc[i32](InstReadU32(rejoin[1..5]))) == resume)
    body_tail_ok := if is_native { AdpEpilogueTail(bytes[pcs[0]..cold.limit_start]) } else { AdpShortTail(bytes[pcs[0]..cold.limit_start]) }
    if !FirstGlintStackChange(bytes[resume..primary.allocation], 0xEC, primary.stack_bytes) ||
        !FirstGlintStackChange(bytes[cold.limit_start..cold.limit_allocated], 0xEC, cold.limit_stack_bytes) ||
        !FirstGlintStackChange(bytes[cold.limit_restored - 4..cold.limit_restored], 0xC4, cold.limit_stack_bytes) ||
        !FirstGlintStackChange(bytes[cold.depth_allocated - 4..cold.depth_allocated], 0xEC, cold.depth_stack_bytes) ||
        !rejoin_ok ||
        !body_tail_ok || !AdpShortTail(bytes[cold.limit_leave..cold.depth_start]) ||
        !AdpShortTail(bytes[cold.depth_leave..ray.end]) {
        return false
    }
    // The descriptor has its own per-copy relocation. The only other writes are the four shim disp32s.
    if relocs.Len() < 5 || (relocs.Len() > 5 && int(relocs[5].at) < ray.end) {
        return false
    }
    desc := masm.Descriptor(layout.FrameKindStub, 0) else { return false }
    site := relocs[0]
    at := primary.descriptor - 4
    if site.kind != masm_x64.RelocKind.Imm32CodeObject || int(site.at) != at || site.arg != 0 ||
        site.aux != 0 || bytes[at - 1] != 0x68 || InstReadU32(bytes[at..primary.descriptor]) != desc {
        return false
    }
    first_shim := if is_native { masm.ShimId.CallNative } else { masm.ShimId.RunRay }
    shims := [first_shim, masm.ShimId.Interrupt, masm.ShimId.StackRangeError, masm.ShimId.DepthRangeError]
    for i in 0..shims.Len() {
        call := relocs[i + 1]
        pc := pcs[i]
        if call.kind != masm_x64.RelocKind.ShimSlot || call.arg != shims[i].Slot() || call.aux != 0 ||
            int(call.at) != pc - 4 ||
            !FirstGlintRelocForm(call.kind, bytes[0..pc], int(call.at), ray.end, 0) {
            return false
        }
    }
    return true
}

AdpEpilogueTail(bytes: []u8): bool {
    // `dec dword ptr [r15 + CxJsDepth]` (41 ff 4f <disp8>) followed by `ShortTail`.
    if bytes.Len() != 4 + 6 {
        return false
    }
    if bytes[0] != 0x41 || bytes[1] != 0xFF || bytes[2] != 0x4F || bytes[3] != Trunc[u8](layout.CxJsDepth) {
        return false
    }
    return AdpShortTail(bytes[4..])
}

AdpShortTail(bytes: []u8): bool {
    tail := b"\x48\x8d\x65\x00\x5d\xc3"
    if bytes.Len() != tail.Len() {
        return false
    }
    for i in 0..tail.Len() {
        if bytes[i] != tail[i] {
            return false
        }
    }
    return true
}

AdpEmit(code: mut masm_x64.Asm, shim: masm.ShimId, abi: masm.ShimAbi): masm_x64.Label {
    start := code.enc.NewLabel()
    code.enc.Bind(start)
    _ = masm.Frame.EmitEntryAdapter(code, shim, abi)
    return start
}

AdpRunRay(cx_addr: uint, fp: u64): u64 {
    return EntDispatchEnv[u64](cx_addr, fp, fn(env: mut runtime.Env, frame_fp: u64): u64 {
        return runtime.AdapterRunRay(env, frame_fp)
    })
}

AdpCallNative(cx_addr: uint, fp: u64): u64 {
    return EntDispatchEnv[u64](cx_addr, fp, fn(env: mut runtime.Env, frame_fp: u64): u64 {
        return runtime.AdapterCallNative(env, frame_fp)
    })
}
