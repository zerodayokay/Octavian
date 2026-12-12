// Why: Tests Glint Spectre bounds-check index masking across elements stores, `Uint32Array` loads, disassembly, and `--dump=code` output.
// What: `GlintHasLine` and tests for `GlintCompileOptions(spectre_index_mask: true)` vs default baseline bytes.
// How: Compiles keyed get/set functions with and without `spectre_index_mask`, verifies bit-exact baseline equivalence when off, and inspects `llvm-objdump` disassembly and `FormatGlintDumpCode` output when on.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_platform.cpu
import masm

GlintHasLine(lines: []str, needle: str): bool {
    for l in lines {
        if l.Has(needle) {
            return true
        }
    }
    return false
}

test "L8-06 glint: GlintCompileOptions defaults spectre_index_mask to false and preserves baseline bytes" (sys: &System) {
    a := sys.arena
    Assert(!GlintCompileOptions.Default().spectre_index_mask)
    var b := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 3)
    args_set := [lumen.OpReg(0), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(0)]
    args_get := [lumen.OpReg(3), lumen.OpReg(0), lumen.OpReg(1), lumen.OpSlot(1)]
    args_ret := [lumen.OpReg(3)]
    _ = try b.Emit(ops.Op.SetKeyed, &args_set)
    _ = try b.Emit(ops.Op.GetKeyed, &args_get)
    _ = try b.Emit(ops.Op.Return, &args_ret)
    record := try b.Build()

    input := GlintCompileInput(
        function_index: 5, code_object_index: 3, ic_table: 2, features: cpu.FeatureSet.V2, scratch_slots: 0,
    )

    off := try CompileGlintWithOptions(a, &record, &input, LookupGlintSpectreElements, none, GlintCompileOptions.Default())
    base := try CompileGlint(a, &record, &input, LookupGlintSpectreElements, none)
    Assert(!off.spectre_index_mask && off.spectre_mask_sites.Len() == 0)
    Assert(off.bytes.Len() == base.bytes.Len())
    for i in 0..off.bytes.Len() {
        Assert(off.bytes[i] == base.bytes[i])
    }

    dump_off := try FormatGlintDumpCode(a, &off)
    Assert(dump_off.Has("spectre-index-mask=off") && dump_off.Has("mask_sites=0"))
    if lines_off := try masm.SpectreDisassemble(sys, off.bytes[0..off.native_end]) {
        Assert(!GlintHasLine(lines_off.Items(), "bsr\tecx, ecx"))
        Assert(!GlintHasLine(lines_off.Items(), "cmovbe\tr8d, ecx"))
    }
}

test "L8-06 glint: GlintCompileOptions(spectre_index_mask: true) emits index mask on elements and typed arrays and dumps sites" (sys: &System) {
    a := sys.arena
    var b := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 3)
    args_set := [lumen.OpReg(0), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(0)]
    args_get := [lumen.OpReg(3), lumen.OpReg(0), lumen.OpReg(1), lumen.OpSlot(1)]
    args_ret := [lumen.OpReg(3)]
    _ = try b.Emit(ops.Op.SetKeyed, &args_set)
    _ = try b.Emit(ops.Op.GetKeyed, &args_get)
    _ = try b.Emit(ops.Op.Return, &args_ret)
    record := try b.Build()

    input := GlintCompileInput(
        function_index: 5, code_object_index: 3, ic_table: 2, features: cpu.FeatureSet.V2, scratch_slots: 0,
    )
    opts := GlintCompileOptions(spectre_index_mask: true, abi: masm.ShimAbi.Win64, full_entry: false)

    on_elems := try CompileGlintWithOptions(a, &record, &input, LookupGlintSpectreElements, none, opts)
    Assert(on_elems.spectre_index_mask && on_elems.spectre_mask_sites.Len() == 2)
    Assert(on_elems.spectre_mask_sites[0].offset < on_elems.spectre_mask_sites[1].offset)

    dump_on := try FormatGlintDumpCode(a, &on_elems)
    Assert(dump_on.Has("spectre-index-mask=on") && dump_on.Has("mask_sites=2") && dump_on.Has("kind=dynamic"))

    if lines_on := try masm.SpectreDisassemble(sys, on_elems.bytes[0..on_elems.native_end]) {
        Assert(GlintHasLine(lines_on.Items(), "cmp\teax, edx"))
        Assert(GlintHasLine(lines_on.Items(), "bsr\tecx, ecx"))
        Assert(GlintHasLine(lines_on.Items(), "cmovbe\tedx, ecx"))
        Assert(GlintHasLine(lines_on.Items(), "and\teax, edx"))
    }

    // Typed-array GetKeyed emitter also emits Spectre index mask under CompileGlintCheckingWithOptions.
    var b_get := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    get_args := [lumen.OpReg(2), lumen.OpReg(0), lumen.OpReg(1), lumen.OpSlot(0)]
    get_ret := [lumen.OpReg(2)]
    _ = try b_get.Emit(ops.Op.GetKeyed, &get_args)
    _ = try b_get.Emit(ops.Op.Return, &get_ret)
    rec_get := try b_get.Build()

    on_ta := try CompileGlintCheckingWithOptions(a, &rec_get, &input, LookupGlintSpectreTypedArray, none, opts)
    Assert(on_ta.spectre_index_mask && on_ta.spectre_mask_sites.Len() == 1)
    if lines_ta := try masm.SpectreDisassemble(sys, on_ta.bytes[0..on_ta.native_end]) {
        Assert(GlintHasLine(lines_ta.Items(), "bsr\tecx, ecx"))
        Assert(GlintHasLine(lines_ta.Items(), "cmovbe\tr8d, ecx"))
        Assert(GlintHasLine(lines_ta.Items(), "and\teax, r8d"))
        // Guards must verify object tag, Uint32Array/ArrayBuffer/detached state, and BoxInt32 <= 0x7FFF_FFFF.
        Assert(GlintHasLine(lines_ta.Items(), "0x7fffffff"))
    }
    if lines_elems := try masm.SpectreDisassemble(sys, on_elems.bytes[0..on_elems.native_end]) {
        // Real elements emitter wraps ring ElemsStart (`add edx, eax`) and clears upper bits (`mov eax, edx`) + hole/barrier checks.
        Assert(GlintHasLine(lines_elems.Items(), "add\tedx, eax"))
        Assert(GlintHasLine(lines_elems.Items(), "mov\teax, edx"))
    }

    // Typed-array GetKeyed with spectre_index_mask: false still clears upper 32 index bits and guards boxable u32 values.
    off_ta := try CompileGlintWithOptions(a, &rec_get, &input, LookupGlintSpectreTypedArray, none, GlintCompileOptions.Default())
    Assert(!off_ta.spectre_index_mask && off_ta.spectre_mask_sites.Len() == 0)
    if lines_ta_off := try masm.SpectreDisassemble(sys, off_ta.bytes[0..off_ta.native_end]) {
        Assert(GlintHasLine(lines_ta_off.Items(), "mov\teax, eax"))
        Assert(!GlintHasLine(lines_ta_off.Items(), "bsr\tecx, ecx"))
    }
}
