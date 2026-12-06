// Why: Staged first-Glint compilation needs tests verifying live identity checks, relocation bounds, and compile-limit refusals.
// What: Unit tests for StageFirstGlint and its verification, refusal, and disassembly checks.
// How: Compiles a verified Ray function into an isolated CodeTable, validates relocations and cold unwind offsets, and asserts refusal on invalid identities or exhausted budgets.

import glint
import layout
import oct_front.lumen
import oct_front.lumen.verify
import oct_front.spectrum.ops
import oct_heap.trusted
import oct_heap.word
import oct_platform.cpu
import oct_platform.vm
import masm
import masm_x64
import std.mem

struct FirstGlintNoChildren {
    unused: u8
}

impl verify.ChildCaptures for FirstGlintNoChildren {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        return none
    }
}

FirstGlintTestVerify(a: &Arena, table: &trusted.CodeTable, cap: &trusted.VerifyCap, index: u32): bool {
    var v := verify.Verifier.New(a)
    limits := verify.Limits(intrinsics: 0, runtime_fns: 0, messages: 0, module_vars: 0)
    children := FirstGlintNoChildren(unused: 0)
    verify.VerifyAndPublish(mut v, a, cap, table.States(), index, &limits, &children) else { return false }
    return true
}

FirstGlintTestRefuses(a: &Arena, table: mut trusted.CodeTable, index: u32, why: layout.CompileErrorKind): bool {
    before := table.AllocatedCount()
    refused := match StageFirstGlint(a, table, index, cpu.FeatureSet.V2) {
        ok(_) { false }
        err(e) { e.kind == why }
    }
    return refused && table.AllocatedCount() == before
}

FirstGlintTestRelocRefusals(a: &Arena, code: &glint.GlintCode, index: u32, code_index: u32): OutOfMemory!bool {
    var sites := try a.Slice[masm_x64.Reloc](code.relocs.Len())
    sites.CopyFrom(code.relocs)
    sites[2].arg = masm.ShimId.GenericOp.Slot()
    unexpected_shim := FirstGlintRelocations(code.bytes, sites[..], code.native_end, index, code_index).IsNone()
    sites[2] = code.relocs[2]
    sites[5].kind = masm_x64.RelocKind.CodeRel32
    direct_call := FirstGlintRelocations(code.bytes, sites[..], code.native_end, index, code_index).IsNone()
    sites[5] = code.relocs[5]
    sites[6].at = sites[5].at
    return unexpected_shim && direct_call && FirstGlintRelocations(code.bytes, sites[..], code.native_end, index, code_index).IsNone()
}

FirstGlintTestCompileLimit(table: mut trusted.CodeTable, index: u32): OutOfMemory!bool {
    var mem_bytes: [8192]u8 = [0; 8192]
    heap := mem.FixedHeap.New(mut mem_bytes[..])
    var a := try Arena.NewIn(heap.Alloc())
    defer a.Free()
    _ = try a.Slice[u8](3072)
    before := table.AllocatedCount()
    limited := match StageFirstGlint(&a, table, index, cpu.FeatureSet.V2) {
        ok(artifact) {
            _ = table.CancelCodeObjectReservation(artifact.reservation)
            false
        }
        err(e) { e.kind == layout.CompileErrorKind.Limit }
    }
    // The index was consumed. FreeEntry refuses an outstanding reservation and accepts a canceled one.
    return limited && table.AllocatedCount() == before + 1 && table.FreeEntry(before)
}

FirstGlintTestDisassembly(sys: &System, code: &glint.GlintCode): OutOfMemory!bool {
    cold := code.win64_cold else { return false }
    listing := try masm_x64.Disassemble(sys, code.bytes[0..code.native_end], false)
    if !listing.found {
        return !masm_x64.ObjdumpRequired(sys)
    }
    lines := try masm_x64.Instructions(sys.arena, listing.text)
    limit_branch := try sys.arena.Fmt("jb\t0x{pc:x} <.text+0x{pc:x}>", (pc: cold.limit_start))
    depth_branch := try sys.arena.Fmt("ja\t0x{pc:x} <.text+0x{pc:x}>", (pc: cold.depth_start))
    var limit_found := false
    var depth_found := false
    var calls := 0
    var returns := 0
    for l in lines.Items() {
        if l.StartsWith("call\t") {
            if !l.StartsWith("call\tqword ptr [rip]") {
                return false
            }
            calls += 1
        } else if l == "ret" {
            returns += 1
        } else if l.StartsWith("int3") || l.StartsWith("<unknown>") {
            return false
        }
        limit_found = limit_found || l == limit_branch
        depth_found = depth_found || l == depth_branch
    }
    return limit_found && depth_found && calls == 4 && returns == 3 && lines.Items()[lines.Len() - 1] == "ret"
}

test "L-450 first Glint stages only the exact live verified identity" (sys: &System) {
    a := sys.arena
    var res := vm.ReservationTable.New(a)
    defer res.Close()
    var space := try trusted.TrustedSpace.New(a, mut res, 41, 1024 * 1024)
    var pool := trusted.TrustedPool.New(mut space, &res)
    var alloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(32, 16).Must()
    var ct := table
    (table: other_table, cap: other_cap) := trusted.CodeTable.NewWithVerifyCap(32, 16).Must()
    var other := other_table

    var rec := glint.DrvVerifiedFunction(a, "function id(x) { return x }").Must()
    index := lumen.MakeFunction(mut ct, &alloc, a, &rec).Must()
    other_index := lumen.MakeFunction(mut other, &alloc, a, &rec).Must()
    Assert(index == other_index)
    Assert(FirstGlintTestRefuses(a, mut ct, index, layout.CompileErrorKind.Verify))
    Assert(!FirstGlintTestVerify(a, &ct, &other_cap, index))
    Assert(FirstGlintTestVerify(a, &ct, &cap, index))
    Assert(FirstGlintTestVerify(a, &other, &other_cap, other_index))
    alias := index + ct.CommittedLen()
    Assert(FirstGlintTestRefuses(a, mut ct, alias, layout.CompileErrorKind.Verify))

    var staged := StageFirstGlint(a, mut ct, index, cpu.FeatureSet.V2).Must()
    Assert(staged.function_index == index && staged.StillLive(&ct))
    Assert(staged.image.Addr() == ct.States().Verified(index).Must().Ref().Addr())
    r := staged.reservation
    foreign := other.ReserveCodeObject(trusted.CodeKindGlintFn).Must()
    Assert(foreign.Index() == r.Index() && !staged.StillLive(&other))
    Assert(ct.GetCodeObject(r.Index()).IsNone() && ct.GetFunction(index).Must().Kind() == trusted.CodeKindRay)
    Assert(other.CancelCodeObjectReservation(foreign))
    code := &staged.code
    for i in 0..staged.shim_return_pcs.Len() {
        pc := int(staged.shim_return_pcs[i])
        Assert(code.bytes[pc - 6] == 0xFF && code.bytes[pc - 5] == 0x15 && pc < code.native_end)
    }
    Assert(FirstGlintTestRelocRefusals(a, code, index, r.Index()).Must())
    Assert(FirstGlintTestDisassembly(sys, code).Must())
    // The same bound artifact preserves the argument on the normal, missing and excess-argument paths.
    for budget in [0, 1] {
        for argc in [0, 1, 2] {
            want := if argc == 0 { word.Undefined } else { word.BoxInt32(100) }
            masm.DrvCheckGlintExecutionFor(a, code.bytes, code.relocs, code.frame_size, 1, 1, argc,
                Trunc[i32](budget), 0, want, [0, r.Index(), index]).Must()
        }
    }
    for sentinel in [word.Exc, word.Term] {
        masm.DrvCheckGlintExecutionFor(a, code.bytes, code.relocs, code.frame_size, 1, 1, 1,
            0, sentinel, sentinel, [0, r.Index(), index]).Must()
    }
    cold := staged.code.win64_cold.Must()
    var shifted := cold
    shifted.limit_start += 1
    staged.code.win64_cold = some(shifted)
    Assert(FirstGlintInspect(&staged.code, index, r.Index()).IsNone())
    staged.code.win64_cold = some(cold)
    staged.code.native_end -= 1
    Assert(FirstGlintInspect(&staged.code, index, r.Index()).IsNone())
    Assert(ct.CancelCodeObjectReservation(r))
    Assert(!staged.StillLive(&ct))
    Assert(FirstGlintTestCompileLimit(mut ct, index).Must())
    retired := StageFirstGlint(a, mut ct, index, cpu.FeatureSet.V2).Must()
    Assert(ct.FreeEntry(index))
    Assert(ct.HasCodeObjectReservation(retired.reservation, trusted.CodeKindGlintFn))
    Assert(!retired.StillLive(&ct))
    Assert(ct.CancelCodeObjectReservation(retired.reservation))

    // Even verified images must agree with the function entry and fully match the canonical instruction stream.
    image := lumen.WriteImage(a, &rec).Must()
    for shape in [(params: 1, regs: 2), (params: 2, regs: 1)] {
        wrong_ar := ct.AllocLumenFunction(&alloc, image, Trunc[u16](shape.params), Trunc[u16](shape.regs)).Must()
        Assert(FirstGlintTestVerify(a, &ct, &cap, wrong_ar))
        Assert(FirstGlintTestRefuses(a, mut ct, wrong_ar, layout.CompileErrorKind.Unsupported))
    }
    var strict := glint.DrvVerifiedFunction(a, "function id(x) { 'use strict'; return x }").Must()
    strict_index := lumen.MakeFunction(mut ct, &alloc, a, &strict).Must()
    Assert(FirstGlintTestVerify(a, &ct, &cap, strict_index))
    Assert(FirstGlintTestRefuses(a, mut ct, strict_index, layout.CompileErrorKind.Unsupported))
    for at in [1, 3, 5] {
        orig := rec.code.Items()[at]
        rec.code.ItemsMut()[at] = if at == 1 { 0 } else { 1 }
        alternative := lumen.MakeFunction(mut ct, &alloc, a, &rec).Must()
        Assert(FirstGlintTestVerify(a, &ct, &cap, alternative))
        Assert(FirstGlintTestRefuses(a, mut ct, alternative, layout.CompileErrorKind.Unsupported))
        rec.code.ItemsMut()[at] = orig
    }
    rec.code.Push(ops.OpCode(ops.Op.Return)).Must()
    rec.code.Push(1).Must()
    tail := lumen.MakeFunction(mut ct, &alloc, a, &rec).Must()
    Assert(FirstGlintTestVerify(a, &ct, &cap, tail))
    Assert(FirstGlintTestRefuses(a, mut ct, tail, layout.CompileErrorKind.Unsupported))
    rec.code.ItemsMut()[1] = 0x7F
    malformed := lumen.MakeFunction(mut ct, &alloc, a, &rec).Must()
    Assert(!FirstGlintTestVerify(a, &ct, &cap, malformed))
    Assert(FirstGlintTestRefuses(a, mut ct, malformed, layout.CompileErrorKind.Verify))
    Assert(FirstGlintTestRefuses(a, mut ct, index, layout.CompileErrorKind.Verify))

    _ = ct.FreeImages(&alloc)
    _ = other.FreeImages(&alloc)
    ct.ReleaseWithVerifyCap(cap)
    other.ReleaseWithVerifyCap(other_cap)
    Assert(alloc.Release().leaked_blocks == 0)
    pool.Close()
    Assert(space.Teardown(mut res) == 0)
}
