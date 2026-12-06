// Why: Standalone Windows unwind verification needs a synthetic-RVA fixture matching the real Helios default prologue and chained cold paths.
// What: HeliosUnwindLayout, HeliosDefaultUnwind, StageHeliosUnwindWitness, and StageHeliosJ44UnwindWitness.
// How: Emits a Helios prologue and cold return sequence through masm_x64 and builds primary and chained UNWIND_INFO/RUNTIME_FUNCTION descriptors against synthetic RVAs.

import layout
import oct_platform.cpu
import masm
import masm_x64

// Synthetic image RVAs matching the Helios default unwind layout, used only by the read-only OS probe.
const HeliosOsPage: u32 = 4096
const HeliosOsTable: u32 = 0x20
const HeliosOsPrimary: u32 = 0x80
const HeliosOsCold: u32 = 0xA0
const HeliosOsCode: u32 = 0x200
const HeliosOsShims: u32 = 0x800
const HeliosOsStep: u32 = 0x900
const HeliosOsIndex: u32 = 5

struct HeliosUnwindLayout {
    region_bytes: u32
    code_at: u32
    primary_at: u32
    cold_at: u32
}

struct HeliosJ44Unwind {
    slow: int
    validate_return: int
    detour: int
    detour_leave: int
    detour_jump: int
    exit: int
}

view struct HeliosDefaultUnwind {
    place: HeliosUnwindLayout
    bytes: []u8
    rows: [2][UnwRuntimeFunctionBytes]u8
    primary: UnwindInfo
    cold: UnwindInfo
    frame: masm.FrameUnwind
    boundaries: masm.FrameColdUnwind
    returns: [3]int
    jump: int
    j44: ?HeliosJ44Unwind
}

// One owner emits, finishes, resolves and relocates the exact fixture. Encoder label IDs are local indices,
// so accepting a caller's labels, code extent or separately assembled bytes would lose their provenance.
StageHeliosUnwindWitness(a: &Arena, frame_bytes: int, place: HeliosUnwindLayout): layout.CompileError!HeliosDefaultUnwind from a {
    var code := masm.HeliosFrameCode(a, cpu.FeatureSet.Baseline)
    var frame := masm.Frame.New(layout.FrameKindHelios)
    frame.PrologueHeliosDefault(mut code, HeliosOsIndex, frame_bytes)
    frame.LoadHeliosDefaultHomes(mut code)
    jump_site := code.enc.NewLabel()
    code.enc.Bind(jump_site)
    code.enc.JmpRelax(frame.Exit())
    if frame_bytes != 88 {
        code.enc.Nop(130)
    }
    trace := try frame.FinishHeliosDefaultWithUnwind(mut code)
    if code.enc.CodeLen() != code.enc.Bytes().Len() {
        fail layout.CompileError.Verify()
    }
    jump := code.enc.LabelOffset(jump_site) else { fail layout.CompileError.Verify() }
    return try FinishHeliosUnwindWitness(a, place, HeliosOsIndex, frame.Win64Unwind(), trace.cold, trace.returns, jump, none, code.enc.Bytes(), code.enc.Relocs())
}

StageHeliosJ44UnwindWitness(a: &Arena, frame_bytes: int, place: HeliosUnwindLayout): layout.CompileError!HeliosDefaultUnwind from a {
    code := try masm.StageHeliosRayDeps(a, HeliosOsIndex, frame_bytes, true, frame_bytes != 88)
    return try FinishHeliosJ44UnwindWitness(a, place, HeliosOsIndex, &code)
}

// The OS probe keeps the native bytes and offsets together, including when they came from the real fold compiler.
FinishHeliosJ44UnwindWitness(a: &Arena, place: HeliosUnwindLayout, index: u32, code: &masm.HeliosRayDepCode): layout.CompileError!HeliosDefaultUnwind from a {
    j44 := HeliosJ44Unwind(slow: code.slow, validate_return: code.validate_return, detour: code.detour,
        detour_leave: code.detour_leave, detour_jump: code.detour_jump, exit: code.exit)
    return try FinishHeliosUnwindWitness(a, place, index, code.frame, code.cold_unwind, code.cold_returns,
        code.return_jump, some(j44), code.Bytes(), code.Relocs())
}

// Every caller takes bytes and offsets from the same finalized encoder.
FinishHeliosUnwindWitness(a: &Arena, place: HeliosUnwindLayout, index: u32, ends: masm.FrameUnwind, cold: masm.FrameColdUnwind,
    returns: [3]int, jump: int, j44: ?HeliosJ44Unwind, bytes: []u8, relocs: []masm_x64.Reloc): layout.CompileError!HeliosDefaultUnwind from a {
    frame_bytes := ends.stack_bytes
    table_end: u32 = HeliosOsTable + 2 * Trunc[u32](UnwRuntimeFunctionBytes)
    if (frame_bytes != 88 && frame_bytes != 4088 && frame_bytes != 4104 &&
        !(j44.IsSome() && frame_bytes == masm.ShimShadowBytes - layout.HeliosClosure)) || place.code_at > place.region_bytes ||
        place.region_bytes <= HeliosOsStep || place.code_at % 4 != 0 ||
        place.code_at < table_end || place.primary_at < table_end || place.cold_at < table_end {
        fail layout.CompileError.Verify()
    }
    native_bytes := bytes.Len()
    if native_bytes > int(place.region_bytes - place.code_at) ||
        ends.push_rbp != 1 || ends.set_rbp != 4 || ends.descriptor != 9 ||
        ends.allocation >= jump || jump >= cold.limit_start ||
        cold.limit_start + 4 != cold.limit_allocated || cold.limit_allocated >= cold.limit_restored - 4 ||
        cold.limit_restored >= cold.limit_range || cold.limit_range >= cold.limit_leave ||
        cold.limit_leave + 6 != cold.limit_step || cold.limit_step + 10 != cold.depth_start ||
        cold.depth_start >= cold.depth_allocated - 4 || cold.depth_allocated >= cold.depth_leave ||
        cold.depth_leave + 6 != native_bytes || cold.limit_stack_bytes != 56 || cold.depth_stack_bytes != masm.ShimShadowBytes {
        fail layout.CompileError.Verify()
    }
    primary := BuildFrameUnwind(ends) else { fail layout.CompileError.Verify() }
    split := place.code_at + Trunc[u32](cold.limit_start)
    end := place.code_at + Trunc[u32](native_bytes)
    row := BuildUnwindFunction(place.region_bytes, place.code_at, split, place.primary_at, &primary) else { fail layout.CompileError.Verify() }
    var chain := UnwindInfo.Begin(0, primary.bytes[3])
    chain.bytes[0] |= 4 << 3 // UNW_FLAG_CHAININFO. The primary describes the fixed allocation and frame register.
    (mut chain.bytes[UnwHeaderBytes..UnwHeaderBytes + UnwRuntimeFunctionBytes]).CopyFrom(row[..])
    chain.used += UnwRuntimeFunctionBytes
    secondary := BuildUnwindFunction(place.region_bytes, split, end, place.cold_at, &chain) else { fail layout.CompileError.Verify() }
    // Both templates must be outside all code and outside each other, even across the primary/cold split.
    primary_end: u32 = place.primary_at + Trunc[u32](primary.used)
    cold_end: u32 = place.cold_at + Trunc[u32](chain.used)
    if end > HeliosOsShims || primary_end > HeliosOsShims || cold_end > HeliosOsShims ||
        (place.primary_at < end && place.code_at < primary_end) ||
        (place.cold_at < end && place.code_at < cold_end) ||
        (place.primary_at < cold_end && place.cold_at < primary_end) {
        fail layout.CompileError.Verify()
    }

    cold_slot := if j44.IsSome() { 6 } else { 1 }
    if relocs.Len() != cold_slot + 4 {
        fail layout.CompileError.Verify()
    }
    sites := [masm.ShimId.Interrupt, masm.ShimId.StackRangeError, masm.ShimId.DepthRangeError]
    var values: [10]u64 = [0; 10]
    values[0] = u64(index)
    values[cold_slot + 2] = u64(HeliosOsStep)
    if !HeliosUnwindReloc(relocs[0], masm_x64.RelocKind.Imm32CodeObject, index, ends.descriptor - 4) ||
        !HeliosUnwindReloc(relocs[cold_slot + 2], masm_x64.RelocKind.SharedStub, masm.SharedStubId.EnterRay.Id(), cold.limit_step + 6) {
        fail layout.CompileError.Verify()
    }
    if dep := j44 {
        if jump >= dep.slow || dep.slow >= dep.validate_return - 6 || dep.validate_return >= dep.detour ||
            dep.detour_leave != dep.detour + 4 || dep.detour_jump != dep.detour_leave + 5 ||
            dep.exit != dep.detour_jump + 5 || cold.limit_start != dep.exit + 10 ||
            int(relocs[1].at) <= ends.allocation || int(relocs[1].at) >= jump ||
            int(relocs[4].at) <= dep.validate_return || int(relocs[4].at) >= dep.detour ||
            !HeliosUnwindReloc(relocs[3], masm_x64.RelocKind.ShimSlot, masm.ShimId.Validate.Slot(), dep.validate_return - 4) ||
            !HeliosUnwindReloc(relocs[5], masm_x64.RelocKind.SharedStub, masm.SharedStubId.EnterRay.Id(), dep.detour_jump + 1) {
            fail layout.CompileError.Verify()
        }
        for slot in [1, 2, 4] {
            at := if slot == 2 { dep.slow + 2 } else { int(relocs[slot].at) }
            if !HeliosUnwindReloc(relocs[slot], masm_x64.RelocKind.Imm32CodeObject, index, at) {
                fail layout.CompileError.Verify()
            }
            values[slot] = u64(index)
        }
        values[3] = u64(HeliosOsShims) + u64(masm.ShimId.Validate.Slot()) * 8
        values[5] = u64(HeliosOsStep)
    }
    for i, id in sites {
        slot := cold_slot + (if i == 2 { 3 } else { i })
        if !HeliosUnwindReloc(relocs[slot], masm_x64.RelocKind.ShimSlot, id.Slot(), returns[i] - 4) {
            fail layout.CompileError.Verify()
        }
        values[slot] = u64(HeliosOsShims) + u64(id.Slot()) * 8
    }
    if returns[0] <= cold.limit_allocated || returns[0] >= cold.limit_restored ||
        returns[1] != cold.limit_leave || returns[2] != cold.depth_leave {
        fail layout.CompileError.Verify()
    }
    var image := a.Slice[u8](native_bytes) else { fail layout.CompileError.Internal() }
    image.CopyFrom(bytes)
    reach := masm_x64.Reach(chunk: 0, chunk_len: u64(place.region_bytes), far: false)
    try masm_x64.Relocate(image, u64(place.code_at), relocs, values[..relocs.Len()], &reach)
    return HeliosDefaultUnwind(place: place, bytes: image[..], rows: [row, secondary], primary: primary, cold: chain,
        frame: ends, boundaries: cold, returns: returns, jump: jump, j44: j44)
}

HeliosUnwindReloc(site: masm_x64.Reloc, kind: masm_x64.RelocKind, arg: u32, at: int): bool {
    return site.kind == kind && site.arg == arg && int(site.at) == at && site.aux == 0
}
