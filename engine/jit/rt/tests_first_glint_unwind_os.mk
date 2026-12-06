// Why: Staged Win64 Glint unwind prefixes need deterministic serialization and optional OS unwind probe coverage.
// What: Unit test emitting and verifying primary, chained cold, and route-3 Win64 unwind artifacts.
// How: Serializes UNWIND_INFO and RUNTIME_FUNCTION bytes into synthetic page offsets and verifies non-code pool relocation.

import glint
import oct_front.lumen
import oct_heap.trusted
import oct_platform.cpu
import oct_platform.vm
import masm
import masm_x64

// For the standalone Windows OS probe. None of the code or the fixture stand-ins are executable.
const FirstGlintProbePage: int = 4096
const FirstGlintProbeRows: int = 32
const FirstGlintProbePrimary: int = 128
const FirstGlintProbeCold: int = 160
const FirstGlintProbeCode: int = 512
const FirstGlintProbeShims: int = 0x800
const FirstGlintProbeRecord: int = 0xA00
const FirstGlintProbeRayCold: int = 0xB00
const FirstGlintProbeShared: int = 0xC00

FirstGlintProbeHex(sys: &System, kind: str, bytes: []u8) {
    sys.Print("GLINT-{k}", (k: kind)) else {}
    for n in bytes {
        sys.Print(" {n:x}", (n: n)) else {}
    }
    sys.Print("\n") else {}
}

FirstGlintProbeChain(primary: [12]u8, info: &UnwindInfo): UnwindInfo {
    // Link the primary row so the backward rejoin remains within one logical procedure.
    var chain := UnwindInfo.Begin(0, info.bytes[3])
    chain.bytes[0] |= 4 << 3 // UNW_FLAG_CHAININFO.
    (mut chain.bytes[UnwHeaderBytes..UnwHeaderBytes + UnwRuntimeFunctionBytes]).CopyFrom(primary[..])
    chain.used += UnwRuntimeFunctionBytes
    return chain
}

FirstGlintProbeFrame(sys: &System, frame_kind: str, ends: masm.FrameUnwind, cold: masm.FrameColdUnwind, end: int) {
    sys.Print("GLINT-{kind}-FRAME {push} {set} {desc} {alloc} {size}\n", (kind: frame_kind,
        push: ends.push_rbp, set: ends.set_rbp, desc: ends.descriptor, alloc: ends.allocation, size: ends.stack_bytes)) else {}
    sys.Print("GLINT-{kind}-COLD {start} {alloc} {restored} {range} {leave} {step} {depth} {da} {dl} {limit_bytes} {depth_bytes} {end}\n", (
        kind: frame_kind, start: cold.limit_start, alloc: cold.limit_allocated, restored: cold.limit_restored, range: cold.limit_range,
        leave: cold.limit_leave, step: cold.limit_step, depth: cold.depth_start, da: cold.depth_allocated, dl: cold.depth_leave,
        limit_bytes: cold.limit_stack_bytes, depth_bytes: cold.depth_stack_bytes, end: end)) else {}
}

FirstGlintProbeListing(sys: &System, kind: str, bytes: []u8): bool {
    listing := masm_x64.Disassemble(sys, bytes, true) else { return false }
    if !listing.found {
        sys.PrintErr("The standalone unwind probe requires llvm-objdump (MK_LLVM or PATH).\n") else {}
        return false
    }
    if listing.text.Len() == 0 {
        return false
    }
    sys.Print("GLINT-LISTING-{kind}\n{listing}\n", (kind: kind, listing: listing.text)) else { return false }
    return true
}

test "L-450 Win64 unwind probe artifact" (sys: &System) {
    a := sys.arena
    var reservations := vm.ReservationTable.New(a)
    defer reservations.Close()
    var space := try trusted.TrustedSpace.New(a, mut reservations, 41, 1024 * 1024)
    var pool := trusted.TrustedPool.New(mut space, &reservations)
    var alloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(32, 16).Must()
    var ct := table
    rec := glint.DrvVerifiedFunction(a, "function id(x) { return x }").Must()
    index := lumen.MakeFunction(mut ct, &alloc, a, &rec).Must()
    Assert(FirstGlintTestVerify(a, &ct, &cap, index))
    staged := StageFirstGlint(a, mut ct, index, cpu.FeatureSet.V2).Must()
    code := &staged.code
    ends := code.win64_prologue
    cold := code.win64_cold.Must()
    info := BuildFrameUnwind(ends).Must()
    start := Trunc[u32](FirstGlintProbeCode)
    split := start + Trunc[u32](cold.limit_start)
    end := start + Trunc[u32](code.native_end)
    page := Trunc[u32](FirstGlintProbePage)
    primary := BuildUnwindFunction(page, start, split, Trunc[u32](FirstGlintProbePrimary), &info).Must()
    chain := FirstGlintProbeChain(primary, &info)
    secondary := BuildUnwindFunction(page, split, end, Trunc[u32](FirstGlintProbeCold), &chain).Must()

    shared := StageFirstAdapterStubs(a).Must()
    shared_start := Trunc[u32](FirstGlintProbeShared)
    plan := FirstUnwindAdapterRows(page, shared_start, &shared).Must()
    ray := shared.ray
    ray_info := BuildFrameUnwind(ray.primary).Must()
    entry_info := BuildEntryUnwind(shared.entry).Must()
    var ray_row: [12]u8 = [0; 12]
    (mut ray_row[..]).CopyFrom(plan.prefix[0][0..UnwRuntimeFunctionBytes])
    ray_chain := FirstGlintProbeChain(ray_row, &ray_info)
    ray_secondary := BuildUnwindFunction(page, shared_start + Trunc[u32](ray.cold.limit_start),
        shared_start + Trunc[u32](ray.end), Trunc[u32](FirstGlintProbeRayCold), &ray_chain).Must()

    var bytes := a.Slice[u8](code.bytes.Len()).Must()
    bytes.CopyFrom(code.bytes)
    var values: [8]u64 = [0; 8]
    for i in 0..code.relocs.Len() {
        r := code.relocs[i]
        values[i] = match r.kind {
            .ShimSlot { Trunc[u64](FirstGlintProbeShims) + u64(r.arg) * 8 }
            .SharedStub {
                Assert(r.arg == masm.SharedStubId.EnterRay.Id())
                u64(shared_start) + u64(shared.image.stubs[r.arg])
            }
            // This one pointer in the non-code pool is rebased by the OS probe once it has its real page address.
            .Abs64Record { Trunc[u64](FirstGlintProbeRecord) }
            .Imm32CodeObject { u64(r.arg) }
            .Imm32Function { u64(r.arg) }
            _ {
                Assert(false)
                0
            }
        }
    }
    reach := masm_x64.Reach(chunk: 0, chunk_len: u64(page), far: false)
    masm_x64.Relocate(bytes, u64(start), code.relocs, values[..], &reach).Must()
    var shared_bytes := a.Slice[u8](shared.image.code.Len()).Must()
    shared_bytes.CopyFrom(shared.image.code)
    var shared_values := a.Slice[u64](shared.image.relocs.Len()).Must()
    for i in 0..shared.image.relocs.Len() {
        r := shared.image.relocs[i]
        shared_values[i] = match r.kind {
            .ShimSlot { Trunc[u64](FirstGlintProbeShims) + u64(r.arg) * 8 }
            .Imm32CodeObject { 17 } // A distinct per-copy index in the synthetic image.
            _ {
                Assert(false)
                0
            }
        }
    }
    masm_x64.Relocate(shared_bytes, u64(shared_start), shared.image.relocs, shared_values[..], &reach).Must()

    // Normal test runs check serialization and relocation without requiring an external tool.
    probe := sys.Env("OCT_FIRST_GLINT_UNWIND_OS") else { "" }
    if probe == "1" {
        sys.Print("GLINT-RVAS {page} {rows} {pinfo} {cinfo} {code} {shims} {record} {pool} {ray_cinfo} {shared} {entry}\n", (
            page: page, rows: FirstGlintProbeRows, pinfo: FirstGlintProbePrimary, cinfo: FirstGlintProbeCold, code: start,
            shims: FirstGlintProbeShims, record: FirstGlintProbeRecord, pool: code.relocs[7].at,
            ray_cinfo: FirstGlintProbeRayCold, shared: shared_start, entry: shared.entry_start)) else {}
        FirstGlintProbeFrame(sys, "IDENTITY", ends, cold, code.native_end)
        FirstGlintProbeFrame(sys, "RAY", ray.primary, ray.cold, ray.end)
        sys.Print("GLINT-IDENTITY-INDEXES {object} {func}\n", (object: staged.reservation.Index(), func: index)) else {}
        glint_pcs := staged.shim_return_pcs
        sys.Print("GLINT-IDENTITY-RETURNS {p0} {p1} {p2} {p3}\n",
            (p0: glint_pcs[0], p1: glint_pcs[1], p2: glint_pcs[2], p3: glint_pcs[3])) else {}
        pcs := ray.shim_return_pcs
        sys.Print("GLINT-RAY-RETURNS {p0} {p1} {p2} {p3}\n", (p0: pcs[0], p1: pcs[1], p2: pcs[2], p3: pcs[3])) else {}
        FirstGlintProbeHex(sys, "PRIMARY-ROW", primary[..])
        FirstGlintProbeHex(sys, "SECONDARY-ROW", secondary[..])
        FirstGlintProbeHex(sys, "PRIMARY-INFO", info.Bytes())
        FirstGlintProbeHex(sys, "SECONDARY-INFO", chain.Bytes())
        FirstGlintProbeHex(sys, "CODE", bytes[..])
        FirstGlintProbeHex(sys, "RAY-PREFIX", plan.prefix[0][0..UnwRuntimeFunctionBytes + ray_info.Bytes().Len()])
        FirstGlintProbeHex(sys, "RAY-COLD-ROW", ray_secondary[..])
        FirstGlintProbeHex(sys, "RAY-COLD-INFO", ray_chain.Bytes())
        FirstGlintProbeHex(sys, "ENTRY-PREFIX", plan.prefix[1][0..UnwRuntimeFunctionBytes + entry_info.Bytes().Len()])
        FirstGlintProbeHex(sys, "SHARED-CODE", shared_bytes[..])
        Assert(FirstGlintProbeListing(sys, "IDENTITY", bytes[..code.native_end]))
        Assert(FirstGlintProbeListing(sys, "RAY", shared_bytes[..ray.end]))
        Assert(FirstGlintProbeListing(sys, "ENTRY", shared_bytes[shared.entry_start..]))
    }
    Assert(ct.CancelCodeObjectReservation(staged.reservation))
    _ = ct.FreeImages(&alloc)
    ct.ReleaseWithVerifyCap(cap)
    Assert(alloc.Release().leaked_blocks == 0)
    pool.Close()
    Assert(space.Teardown(mut reservations) == 0)
}
