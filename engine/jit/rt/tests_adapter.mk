// Why: Adapter stub assembly and shim signature validation need unit tests independent of live code execution.
// What: Tests for adapter shim slot binding, missing Env refusal, and staged EnterRay extent and spill-map verification.
// How: Inspects ShimBodyTable slot behavior with zeroed context and disassembles BuildAdapterStubs output to assert exact sizes and empty spill maps.

import oct_heap.cx
import oct_heap.stack
import oct_heap.word
import masm
import masm_x64
import std.raw

test "J13 adapter shims use the fixed typed slots and refuse a missing Env loan" {
    addrs := ShimBodyTable()
    ray: EntShimTwo = AdpRunRay
    native: EntShimTwo = AdpCallNative
    Assert(addrs[masm.ShimId.RunRay.Slot()] == EntBodyAddr(&ray) && EntBodyAddr(&ray) != 0)
    Assert(addrs[masm.ShimId.CallNative.Slot()] == EntBodyAddr(&native) && EntBodyAddr(&native) != 0)
    var c := cx.NewCx()
    cx_addr := raw.Addr(raw.Of(&c))
    Assert(ray(0, 0) == word.Exc && native(0, 0) == word.Exc)
    Assert(ray(cx_addr, 0) == word.Exc && native(cx_addr, 0) == word.Exc)
    entry := stack.EntryRecord(caller_vm_sp: 0, prev_entry_top: 0, prev_exit_fp: 0, prev_exit_pc: 0,
        caller_realm: 0, start_rbp: 0, env: 0)
    c.entry_top = raw.Addr(raw.Of(&entry))
    Assert(ray(cx_addr, 0) == word.Exc && native(cx_addr, 0) == word.Exc)
}

test "L-450 staged EnterRay records the exact frozen extent and four empty spill-map PCs" (sys: &System) {
    staged := try StageFirstAdapterStubs(sys.arena)
    old := try BuildAdapterStubs(sys.arena)
    image := staged.image
    Assert(UnwTestEqual(image.code, old.code) && image.stubs.Len() == old.stubs.Len())
    for i in 0..image.stubs.Len() {
        Assert(image.stubs[i] == old.stubs[i])
    }
    Assert(image.relocs.Len() == old.relocs.Len())
    for i in 0..image.relocs.Len() {
        site := image.relocs[i]
        prev := old.relocs[i]
        Assert(site.kind == prev.kind && site.at == prev.at && site.arg == prev.arg && site.aux == prev.aux)
    }
    ray := staged.ray
    bytes := image.code[ray.start..ray.end]
    cold := ray.cold
    Assert(ray.start == int(image.stubs[masm.SharedStubId.EnterRay.Id()]))
    Assert(ray.end == int(image.stubs[masm.SharedStubId.EnterNative.Id()]))
    Assert(staged.entry_start == int(image.stubs[SharedEntryStubId]) && staged.entry_end == image.code.Len())
    maps := stack.StackMaps.Of(staged.ray_maps[..])
    Assert(maps.Count() == ray.shim_return_pcs.Len())
    for pc in ray.shim_return_pcs {
        at := Trunc[u32](pc)
        Assert(maps.Lookup(at).Must().Len() == 0)
        Assert(maps.Lookup(at - 1).IsNone() && maps.Lookup(at + 1).IsNone())
    }
    resume := ray.primary.allocation - 4
    Assert(FirstUnwindTestJccTarget(bytes, resume, 0x82).Must() == cold.limit_start)
    var depth_branch := false
    for after in ray.primary.allocation + 6..ray.shim_return_pcs[0] {
        if target := FirstUnwindTestJccTarget(bytes, after, 0x87) {
            depth_branch = depth_branch || target == cold.depth_start
        }
    }
    Assert(depth_branch)
    var altered := ray
    altered.shim_return_pcs[1] += 1
    Assert(!AdpVerifyRay(image.code, image.relocs, &altered))
    altered = ray
    altered.cold.limit_allocated += 1
    Assert(!AdpVerifyRay(image.code, image.relocs, &altered))
    var sites := sys.arena.Slice[masm_x64.Reloc](image.relocs.Len()).Must()
    sites.CopyFrom(image.relocs)
    sites[3].arg = masm.ShimId.DepthRangeError.Slot()
    Assert(!AdpVerifyRay(image.code, sites[..], &ray))
    var altered_code := try sys.arena.Slice[u8](image.code.Len())
    altered_code.CopyFrom(image.code)
    altered_code[cold.limit_restored + 1] += 1
    Assert(!AdpVerifyRay(altered_code[..], image.relocs, &ray))
    altered_code[cold.limit_restored + 1] -= 1
    altered_code[cold.limit_start - 2] = 0x5B
    Assert(!AdpVerifyRay(altered_code[..], image.relocs, &ray))
}
