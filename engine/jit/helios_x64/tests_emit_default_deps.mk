// Why: verifies that dependency-guarded Helios frames bind GC closure stack maps at
// both the dependency-validation shim and the three cold prologue shim return PCs.
// What: 1 test checking StageHeliosRayDeps relocations and StageHeliosDefaultRoots.
// How: stages a code object, builds its SmapBuild table, and verifies exact root
// location at each shim PC and none at PC +/- 1.

import helios_ir
import layout
import oct_heap.stack
import oct_heap.trusted
import oct_platform.vm
import masm

test "HX20 default J44: closure map binds the final Validate and three prologue shim PCs" (sys: &System) {
    a := sys.arena
    entry: u64 = 0x1000
    var table := try trusted.CodeTable.New(256, 16)
    defer table.Release()
    _ = try table.AllocRayFunction(0, 1)
    index := try table.AllocCodeObject(trusted.CodeKindHeliosFn, entry)
    ends := try masm.StageHeliosRayDeps(a, index, 56, true, true)
    bytes := ends.Bytes()
    Assert(bytes[ends.body] == 0xE9 && ends.slow - ends.body == 135)
    pcs := [ends.validate_return, ends.cold_returns[0], ends.cold_returns[1], ends.cold_returns[2]]
    ids := [masm.ShimId.Validate, masm.ShimId.Interrupt, masm.ShimId.StackRangeError, masm.ShimId.DepthRangeError]
    empty: [0]helios_ir.MachMapSlot = []
    var build := try SmapBuild.New(a)
    for pc in pcs {
        Assert(pc > 0 && pc < bytes.Len())
        try build.Add(a, Trunc[u32](pc), empty[..])
    }
    Assert(build.Count() == 4 && build.MapCount() == 1)
    words := try build.Finish(a)
    maps := stack.StackMaps.Of(words)
    range := vm.CodeRange(start: entry, end: entry + Trunc[u64](bytes.Len()), code_index: index, cluster_id: 42)
    staged := stack.StageHeliosDefaultRoots(&table, range, words).Must()
    desc := 0x2000_0000 | u64(index)
    for pc in pcs {
        addr := entry + Trunc[u64](pc)
        Assert(staged.Locate(&range, addr, desc, 0x2020, 0x2000, 0x2030).Must() == 0x2008)
        Assert(staged.Locate(&range, addr - 1, desc, 0x2020, 0x2000, 0x2030).IsNone())
        Assert(staged.Locate(&range, addr + 1, desc, 0x2020, 0x2000, 0x2030).IsNone())
    }
    var calls := 0
    var object_sites := 0
    var rays := 0
    Assert(ends.validate_return < ends.detour && ends.detour < ends.cold_unwind.limit_start)
    for r in ends.Relocs() {
        match r.kind {
            .ShimSlot {
                Assert(calls < 4 && r.arg == ids[calls].Slot())
                pc := r.at + 4
                Assert(int(pc) == pcs[calls] && bytes[int(pc) - 6] == 0xFF && bytes[int(pc) - 5] == 0x15)
                Assert(IselTHas(&maps, pc, [i64(layout.HeliosClosure)][..], [true][..]))
                Assert(maps.Lookup(pc - 1).IsNone() && maps.Lookup(pc + 1).IsNone())
                calls += 1
            }
            .Imm32CodeObject {
                Assert(r.arg == index)
                object_sites += 1
            }
            .SharedStub {
                Assert(r.arg == masm.SharedStubId.EnterRay.Id())
                rays += 1
            }
            _ { Assert(false) }
        }
    }
    Assert(calls == 4 && object_sites == 4 && rays == 2 && maps.Count() == 4)
}
