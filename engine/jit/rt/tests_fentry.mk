// Why: First-install adapter resolution needs tests verifying committed SharedStubs lookup and refusal of missing regions or partial copies.
// What: Unit test for ClusterCode.StageEntryAdapters.
// How: Installs a real BuildAdapterStubs image into a temporary ClusterCode and verifies both resolved adapter offsets and error paths.

import oct_heap.trusted
import oct_platform.vm
import masm_x64

test "J45 stages committed SharedStubs and synthetic entries name the adapter prologues" (sys: &System) {
    a := sys.heap.Alloc()
    var inst := CodeInstaller.New(a, 1).Must()
    defer inst.Release()
    var cc := ClusterCode.New(a, InstTestCluster).Must()
    defer cc.Release()
    var ct := trusted.CodeTable.New(64, 64).Must()
    defer ct.Release()

    ray := ct.AllocRayFunction(2, 3).Must()
    native := ct.AllocNativeFunction().Must()
    Assert(ct.GetFunction(ray).Must().EntryAddr() == 0 && ct.GetFunction(native).Must().EntryAddr() == 0)
    shims := ShimBodyTable()
    inst.SetShims(shims[..]).Must()
    img := BuildAdapterStubs(sys.arena).Must()
    cc.SetSharedStubs(img).Must()
    no_relocs: [0]masm_x64.Reloc = []
    no_tables: [0]u64 = []
    objects := [InstallObject(kind: trusted.CodeKindGlintFn, code: b"\xC3", relocs: no_relocs[..], record_tables: no_tables[..],
        code_index: InstallNoIndex, lead_granules: 0)]
    cc.Place(&inst, &ct, objects[..]).Must()
    chunk := cc.st.chunks.slots[cc.st.batch.items[0].slot].chunk.Must()
    region := chunk.RegionChunk().Base()
    Assert(AdpStageRefused(&cc, &ct, region))
    cc.Commit(&inst, mut ct).Must()
    Assert(AdpStageRefused(&cc, &ct, 0))

    targets := cc.StageEntryAdapters(&ct, region).Must()
    range := vm.CodeMapLookup(targets.ray).Must()
    Assert(range.start == targets.ray && range.end - range.start == Cast[u64](img.code.Len()))
    Assert(ct.GetCodeObject(range.code_index).Must().Kind() == trusted.CodeKindSharedStubs)
    Assert(targets.native - targets.ray == u64(img.stubs[1]))
    Assert(ct.GetFunction(ray).Must().EntryAddr() == 0 && ct.GetFunction(native).Must().EntryAddr() == 0)
    var other := trusted.CodeTable.New(64, 64).Must()
    defer other.Release()
    Assert(AdpStageRefused(&cc, &other, region))
    Assert(cc.Records()[0].kind == trusted.CodeKindSharedStubs)
    length := cc.Records()[0].length
    cc.st.records[0].length = length - 1
    Assert(AdpStageRefused(&cc, &ct, region))
    cc.st.records[0].length = length

    // Only this synthetic fixture publishes the staged addresses. It reads the targets for decoding.
    Assert(ct.PatchAdapters(targets.ray, targets.native) == 2)
    ray_after := ct.AllocRayFunction(1, 5).Must()
    native_after := ct.AllocNativeFunction().Must()
    Assert(ct.GetFunction(ray).Must().Arity() == 2 && ct.GetFunction(ray).Must().Regs() == 3)
    Assert(ct.GetFunction(ray_after).Must().EntryAddr() == targets.ray)
    Assert(ct.GetFunction(native_after).Must().EntryAddr() == targets.native)
    for i in 0..2 {
        idx := if i == 0 { ray } else { native }
        addr := ct.GetFunction(idx).Must().EntryAddr()
        Assert(addr == if i == 0 { targets.ray } else { targets.native })
        var bytes := try sys.arena.Slice[u8](Cast[int](img.stubs[i + 1] - img.stubs[i]))
        for k in 0..bytes.Len() {
            bytes[k] = InstTestByteAt(addr + Cast[u64](k))
        }
        d := try masm_x64.Disassemble(sys, bytes[..], false)
        if !d.found {
            Assert(!masm_x64.ObjdumpRequired(sys))
        } else {
            lines := try masm_x64.Instructions(sys.arena, d.text)
            Assert(lines.Len() > 11 && lines[0] == "push\trbp" && lines[1] == "mov\trbp, rsp" && lines[2] == "push\t0x40000000")
            Assert(lines[3].StartsWith("lea\trax, [rsp - ") && lines[4].StartsWith("cmp\trax, qword ptr [r15"))
            Assert(lines[5].StartsWith("jb\t") && (lines[6] == "mov\trsp, rax" || lines[6] == "sub\trsp, 0x28"))
            Assert(lines[7].StartsWith("mov\teax, dword ptr [r15") && lines[8] == "inc\teax")
            Assert(lines[9].StartsWith("mov\tdword ptr [r15") && lines[10].StartsWith("cmp\teax, dword ptr [r15"))
            Assert(lines[11].StartsWith("ja\t"))
        }
    }
}

AdpStageRefused(cc: &ClusterCode, ct: &trusted.CodeTable, region: u64): bool {
    _ = cc.StageEntryAdapters(ct, region) else { return true }
    return false
}
