// Why: Helios default Win64 unwind templates need tests verifying prologue/cold serialization and synthetic-RVA layout bounds.
// What: Test for StageHeliosUnwindWitness and StageHeliosJ44UnwindWitness.
// How: Disassembles and verifies backward stack-probe displacements and checks refusal of overlapping or out-of-bounds unwind templates.

import glint
import layout
import oct_front.lumen
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import masm
import masm_x64

HeliosOsHex(sys: &System, name: str, bytes: []u8): WriteError!void {
    try sys.Print("HELIOS-{name}", (name))
    for b in bytes {
        try sys.Print(" {b:x}", (b))
    }
    try sys.Print("\n")
}

HeliosUnwindRefused(a: &Arena, frame_bytes: int, place: HeliosUnwindLayout): bool {
    _ = StageHeliosUnwindWitness(a, frame_bytes, place) else { return true }
    return false
}

test "HX20 Win64 default unwind probe artifact" (sys: &System) {
    a := sys.arena
    at := HeliosUnwindLayout(region_bytes: HeliosOsPage, code_at: HeliosOsCode, primary_at: HeliosOsPrimary, cold_at: HeliosOsCold)
    probe := sys.Env("OCT_HELIOS_UNWIND_OS") else { "" }
    for case in 0..7 {
        fold := case == 6
        if fold && probe != "fold" {
            continue
        }
        j44 := case >= 3
        size := if fold { masm.ShimShadowBytes - layout.HeliosClosure } else { [88, 4088, 4104][case % 3] }
        var object_index := HeliosOsIndex
        unwind := if fold {
            var reservations := vm.ReservationTable.New(a)
            defer reservations.Close()
            var space := trusted.TrustedSpace.New(a, mut reservations, 41, 1024 * 1024).Must()
            var pool := trusted.TrustedPool.New(mut space, &reservations)
            var alloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
            (table, cap) := trusted.CodeTable.NewPreparedWithVerifyCap(32, 16).Must()
            var ct := table
            rec := glint.DrvVerifiedFunction(a, "'use strict'; function fold() { return 17 + 19 }").Must()
            index := lumen.MakeFunction(mut ct, &alloc, a, &rec).Must()
            Assert(FirstGlintTestVerify(a, &ct, &cap, index))
            image := ct.States().Verified(index).Must().Ref()
            stage := StageNoDebug(a, mut ct, index, image, 7).Must()
            object_index = stage.Index()
            artifact := stage.CompileFold(a).Must()
            actual := FinishHeliosJ44UnwindWitness(a, at, object_index, artifact.Native()).Must()
            Assert(stage.Close(0))
            Assert(ct.FreeImages(&alloc) == 1)
            ct.ReleaseWithVerifyCap(cap)
            Assert(alloc.Release().leaked_blocks == 0)
            pool.Close()
            Assert(space.Teardown(mut reservations) == 0)
            actual
        } else if j44 {
            try StageHeliosJ44UnwindWitness(a, size, at)
        } else {
            try StageHeliosUnwindWitness(a, size, at)
        }
        ends := unwind.frame
        cold := unwind.boundaries
        bytes := unwind.bytes
        n := bytes.Len()
        split := HeliosOsCode + Trunc[u32](cold.limit_start)
        Assert(InstReadU32(unwind.rows[0][0..4]) == HeliosOsCode && InstReadU32(unwind.rows[0][4..8]) == split)
        Assert(InstReadU32(unwind.rows[0][8..12]) == HeliosOsPrimary)
        Assert(InstReadU32(unwind.rows[1][0..4]) == split && InstReadU32(unwind.rows[1][4..8]) == HeliosOsCode + Trunc[u32](n))
        Assert(InstReadU32(unwind.rows[1][8..12]) == HeliosOsCold)
        Assert(UnwTestEqual(unwind.cold.Bytes()[0..4], b"\x21\x00\x00\x05"))
        Assert(UnwTestEqual(unwind.cold.Bytes()[4..], unwind.rows[0][..]))
        Assert(UnwTestEqual(bytes[0..5], b"\x55\x48\x89\xE5\x68"))
        Assert(InstReadU32(bytes[5..9]) == (Trunc[u32](layout.FrameKindHelios) << Trunc[u32](layout.DescriptorKindShift) | object_index))
        Assert(UnwTestEqual(bytes[cold.limit_start..cold.limit_allocated], b"\x48\x83\xEC\x38"))
        Assert(UnwTestEqual(bytes[cold.limit_restored - 4..cold.limit_restored], b"\x48\x83\xC4\x38"))
        Assert(UnwTestEqual(bytes[cold.depth_allocated - 4..cold.depth_allocated], b"\x48\x83\xEC\x20"))
        for leave in [cold.limit_leave, cold.depth_leave] {
            Assert(UnwTestEqual(bytes[leave..leave + 6], b"\x48\x8D\x65\x00\x5D\xC3"))
        }
        Assert(UnwTestEqual(bytes[cold.limit_step..cold.limit_step + 6], b"\x48\x8D\x65\x00\x5D\xE9"))
        Assert(bytes[unwind.jump] == (if size < 128 { 0xEB } else { 0xE9 }))
        // Decode the actual backward displacement to the shared stack allocation/probe sequence.
        rejoin := cold.limit_restored
        target := if bytes[rejoin] == 0xEB {
            rejoin + 2 + int(Trunc[i8](bytes[rejoin + 1]))
        } else {
            Assert(bytes[rejoin] == 0xE9)
            rejoin + 5 + int(Trunc[i32](InstReadU32(bytes[rejoin + 1..rejoin + 5])))
        }
        Assert(target > ends.descriptor && target < ends.allocation && target < rejoin)
        if size != 4104 {
            Assert(ends.allocation - target == (if size < 128 { 4 } else { 7 }))
        }
        if size < 128 {
            Assert(UnwTestEqual(bytes[target..target + 3], b"\x48\x83\xEC") && bytes[target + 3] == Trunc[u8](size))
        } else {
            expected := if size == 4104 { b"\x48\xC7\xC0\x00\xF0\xFF\xFF" } else { b"\x48\x81\xEC\xF8\x0F\x00\x00" }
            Assert(UnwTestEqual(bytes[target..target + expected.Len()], expected))
        }

        if fold || (!j44 && probe == "1") || (j44 && probe == "j44") {
            try sys.Print("HELIOS-BEGIN {size}\n", (size))
            try sys.Print("HELIOS-PLACEMENT {page} {table} {pinfo} {cinfo} {text} {shims} {step}\n", (
                page: unwind.place.region_bytes, table: HeliosOsTable, pinfo: unwind.place.primary_at, cinfo: unwind.place.cold_at,
                text: unwind.place.code_at, shims: HeliosOsShims, step: HeliosOsStep))
            try sys.Print("HELIOS-FRAME {push} {set} {desc} {alloc} {size}\n", (
                push: ends.push_rbp, set: ends.set_rbp, desc: ends.descriptor, alloc: ends.allocation, size: ends.stack_bytes))
            try sys.Print("HELIOS-COLD {start} {alloc} {restored} {range} {leave} {step} {depth} {da} {dl} {limit_bytes} {depth_bytes} {end}\n", (
                start: cold.limit_start, alloc: cold.limit_allocated, restored: cold.limit_restored, range: cold.limit_range,
                leave: cold.limit_leave, step: cold.limit_step, depth: cold.depth_start, da: cold.depth_allocated, dl: cold.depth_leave,
                limit_bytes: cold.limit_stack_bytes, depth_bytes: cold.depth_stack_bytes, end: n))
            try sys.Print("HELIOS-RETURNS {a} {b} {c}\n", (a: unwind.returns[0], b: unwind.returns[1], c: unwind.returns[2]))
            if dep := unwind.j44 {
                try sys.Print("HELIOS-J44 {body} {slow} {validate} {detour} {leave} {jump} {exit}\n", (
                    body: unwind.jump, slow: dep.slow, validate: dep.validate_return, detour: dep.detour,
                    leave: dep.detour_leave, jump: dep.detour_jump, exit: dep.exit))
            }
            if fold {
                try sys.Print("HELIOS-FOLD {index} {value:x}\n", (index: object_index, value: word.BoxInt32(36)))
            }
            try HeliosOsHex(sys, "PRIMARY-ROW", unwind.rows[0][..])
            try HeliosOsHex(sys, "COLD-ROW", unwind.rows[1][..])
            try HeliosOsHex(sys, "PRIMARY-INFO", unwind.primary.Bytes())
            try HeliosOsHex(sys, "COLD-INFO", unwind.cold.Bytes())
            try HeliosOsHex(sys, "CODE", bytes)
            listing := try masm_x64.Disassemble(sys, bytes, true)
            Assert(listing.found && listing.text.Len() > 0)
            try sys.Print("HELIOS-LISTING\n{listing}\nHELIOS-END\n", (listing: listing.text))
        }
    }
    Assert(HeliosUnwindRefused(a, 104, at))
    Assert(HeliosUnwindRefused(a, 88, HeliosUnwindLayout(region_bytes: HeliosOsPage, code_at: HeliosOsCode,
        primary_at: HeliosOsPrimary, cold_at: HeliosOsPrimary + 4)))
    Assert(HeliosUnwindRefused(a, 88, HeliosUnwindLayout(region_bytes: HeliosOsPage, code_at: HeliosOsCode,
        primary_at: HeliosOsCode + 256, cold_at: HeliosOsCold)))
    Assert(HeliosUnwindRefused(a, 88, HeliosUnwindLayout(region_bytes: HeliosOsPage, code_at: HeliosOsCode,
        primary_at: HeliosOsPrimary, cold_at: HeliosOsPage - 4)))
    Assert(HeliosUnwindRefused(a, 88, HeliosUnwindLayout(region_bytes: HeliosOsPage, code_at: HeliosOsCode,
        primary_at: HeliosOsTable + 4, cold_at: HeliosOsCold)))
    Assert(HeliosUnwindRefused(a, 88, HeliosUnwindLayout(region_bytes: HeliosOsPage, code_at: HeliosOsShims,
        primary_at: HeliosOsPrimary, cold_at: HeliosOsCold)))
    Assert(HeliosUnwindRefused(a, 88, HeliosUnwindLayout(region_bytes: 0xFFFF_FFFF, code_at: 0xFFFF_FFF0,
        primary_at: HeliosOsPrimary, cold_at: HeliosOsCold)))
    Assert(HeliosUnwindRefused(a, 88, HeliosUnwindLayout(region_bytes: 0xFFFF_FFFF, code_at: HeliosOsCode,
        primary_at: 0xFFFF_FFFC, cold_at: HeliosOsCold)))
}
