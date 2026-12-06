// Why: Staged first-Glint installation needs an isolated verified compile artifact whose relocations and cold unwind offsets are checked before placement.
// What: FirstGlint staging, verification, compilation, relocation inspection, and live-identity helpers.
// How: Reads a verified Ray function record under exclusive code-table access, compiles it with Glint, and validates every relocation, instruction boundary, and trailing pool alignment.

import glint
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.trusted
import oct_platform.cpu
import masm
import masm_x64

// Private compile artifact for staged first-Glint installation.
view struct FirstGlint {
    function_index: u32
    image: trusted.ImageRef
    reservation: trusted.CodeObjectReservation
    code: glint.GlintCode
    // All four shims may collect; each return PC has an empty native spill map.
    shim_return_pcs: [4]u32
}

// This path reserves a slot but installs nothing. Run at a safepoint with exclusive access to the live table.
// Keep that same table alive until placement consumes the reservation or the caller cancels it.
StageFirstGlint(a: &Arena, table: mut trusted.CodeTable, function_index: u32, features: cpu.FeatureSet): layout.CompileError!FirstGlint from a {
    (image, record: rec) := try FirstGlintRead(a, &*table, function_index)
    reservation := table.ReserveCodeObject(trusted.CodeKindGlintFn) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    return FirstGlintCompile(a, &*table, function_index, image, reservation, &rec, features) else err {
        if !table.CancelCodeObjectReservation(reservation) {
            fail layout.CompileError.Internal()
        }
        fail err
    }
}

FirstGlintRead(a: &Arena, table: &trusted.CodeTable, function_index: u32): layout.CompileError!(image: trusted.ImageRef, record: lumen.CodeRecord) from a {
    entry := FirstGlintRayEntry(table, function_index) else { fail layout.CompileError.Verify() }
    img := table.States().Verified(function_index) else { fail layout.CompileError.Verify() }
    image := img.Ref()
    rec := lumen.ReadImage(a, img.Bytes()) else err {
        match err {
            OutOfMemory { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
            _ { fail layout.CompileError.Verify() }
        }
    }
    if !FirstGlintIdentity(&rec, &entry) {
        fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
    }
    return (image: image, record: rec)
}

// Recheck from the live table before handing the artifact to placement under the same exclusive authority.
FirstGlint.StillLive(&self, table: &trusted.CodeTable): bool {
    if !table.HasCodeObjectReservation(self.reservation, trusted.CodeKindGlintFn) ||
        FirstGlintRayEntry(table, self.function_index).IsNone() {
        return false
    }
    img := table.States().Verified(self.function_index) else { return false }
    return img.Ref().Addr() == self.image.Addr()
}

FirstGlintRayEntry(table: &trusted.CodeTable, function_index: u32): ?trusted.CodeTableEntry {
    // GetFunction masks the index. The function-state lookup also checks its exact slot independently.
    if function_index >= table.AllocatedCount() || function_index > layout.DescriptorIndexMask {
        return none
    }
    entry := table.GetFunction(function_index) else { return none }
    if entry.Kind() != trusted.CodeKindRay || entry.CodeIndex() != 0 {
        return none
    }
    return some(entry)
}

FirstGlintIdentity(rec: &lumen.CodeRecord, entry: &trusted.CodeTableEntry): bool {
    if rec.kind != lumen.FunctionKind.Normal || rec.flags != lumen.FlagSimpleParams ||
        rec.param_count != 1 || rec.reg_count != 1 || rec.local_count != 0 || rec.length != 1 ||
        rec.param_count != entry.Arity() || rec.reg_count != entry.Regs() ||
        rec.handlers.Len() != 0 || rec.captures.Len() != 0 || rec.slots.Len() != 0 || rec.consts.Len() != 0 ||
        rec.suspends.Len() != 0 || rec.IsTdzReg(2) {
        return false
    }
    // Lumen register 1 is x; register 2 is the generator's epilogue temporary. Match the complete narrow form.
    ret := ops.OpCode(ops.Op.Return)
    bytes := rec.code.Items()
    return bytes.Len() == 6 && bytes[0] == ret && bytes[1] == 1 &&
        bytes[2] == ops.OpCode(ops.Op.LdUndef) && bytes[3] == 2 && bytes[4] == ret && bytes[5] == 2
}

FirstGlintCompile(a: &Arena, table: &trusted.CodeTable, function_index: u32, image: trusted.ImageRef,
    reservation: trusted.CodeObjectReservation, rec: &lumen.CodeRecord, features: cpu.FeatureSet): layout.CompileError!FirstGlint from a {
    code_index := reservation.Index()
    (code, shims: pcs) := try FirstGlintEmit(a, function_index, code_index, rec, features)
    staged := FirstGlint(function_index: function_index, image: image, reservation: reservation, code: code, shim_return_pcs: pcs)
    if !staged.StillLive(table) {
        fail layout.CompileError.Verify()
    }
    return staged
}

FirstGlintEmit(a: &Arena, function_index: u32, code_index: u32, rec: &lumen.CodeRecord,
    features: cpu.FeatureSet): layout.CompileError!(code: glint.GlintCode, shims: [4]u32) from a {
    // The reserved index goes into the descriptor. The IC-table relocation uses record-table ID 0.
    input := glint.GlintCompileInput(function_index: function_index, code_object_index: code_index,
        ic_table: 0, features: features, scratch_slots: 0)
    code := try glint.CompileGlintSingletons(a, rec, &input)
    pcs := FirstGlintInspect(&code, function_index, code_index) else { fail layout.CompileError.Verify() }
    return (code: code, shims: pcs)
}

FirstGlintInspect(code: &glint.GlintCode, function_index: u32, code_index: u32): ?[4]u32 {
    pairs := code.pc_pairs
    ends := code.win64_prologue
    cold := code.win64_cold else { return none }
    bytes := code.bytes
    if code.ic_site_count != 0 || code.script_constants.Len() != 0 || code.stack_maps.Len() != 0 ||
        code.frame_size != masm.GlintFrameSize(0) || ends.stack_bytes != code.frame_size || BuildFrameUnwind(ends).IsNone() ||
        ends.push_rbp != 1 || ends.set_rbp != 4 || ends.descriptor != 9 ||
        pairs.Len() != 3 || pairs[0].bytecode_pc != 0 || pairs[1].bytecode_pc != 2 || pairs[2].bytecode_pc != 4 ||
        int(pairs[0].code_pc) <= ends.allocation || pairs[0].code_pc >= pairs[1].code_pc || pairs[1].code_pc >= pairs[2].code_pc ||
        int(pairs[2].code_pc) >= cold.limit_start || cold.limit_start >= code.native_end || code.native_end >= bytes.Len() {
        return none
    }
    pcs := FirstGlintRelocations(bytes, code.relocs, code.native_end, function_index, code_index) else { return none }
    if !FirstGlintColdMatches(bytes[0..code.native_end], &cold, pcs, code.relocs[5]) ||
        !FirstGlintStackChange(bytes[ends.allocation - 4..ends.allocation], 0xEC, code.frame_size) {
        return none
    }
    return some(pcs)
}

FirstGlintColdMatches(bytes: []u8, cold: &masm.FrameColdUnwind, pcs: [4]u32, step: masm_x64.Reloc): bool {
    step_disp := int(step.at)
    if cold.limit_stack_bytes != masm.ShimShadowBytes + layout.FrameWordBytes || cold.depth_stack_bytes != masm.ShimShadowBytes ||
        int(pcs[0]) >= cold.limit_start || cold.limit_start >= cold.limit_allocated || cold.limit_allocated >= int(pcs[1]) ||
        int(pcs[1]) >= cold.limit_restored || cold.limit_restored >= cold.limit_range || cold.limit_range >= cold.limit_leave ||
        cold.limit_leave != int(pcs[2]) || cold.limit_leave >= cold.limit_step || cold.limit_step >= step_disp ||
        step_disp + step.kind.Width() != cold.depth_start || cold.depth_start + 4 > cold.depth_allocated ||
        cold.depth_allocated >= cold.depth_leave || cold.depth_leave != int(pcs[3]) || cold.depth_leave >= bytes.Len() {
        return false
    }
    return FirstGlintStackChange(bytes[cold.limit_start..cold.limit_allocated], 0xEC, cold.limit_stack_bytes) &&
        FirstGlintStackChange(bytes[cold.limit_restored - 4..cold.limit_restored], 0xC4, cold.limit_stack_bytes) &&
        FirstGlintStackChange(bytes[cold.depth_allocated - 4..cold.depth_allocated], 0xEC, cold.depth_stack_bytes) &&
        bytes[bytes.Len() - 1] == 0xC3
}

// The restricted frame fits the shortest 64-bit `sub/add rsp, imm8` encoding.
FirstGlintStackChange(bytes: []u8, op: u8, size: int): bool {
    return bytes.Len() == 4 && size > 0 && size < 128 && bytes[0] == 0x48 && bytes[1] == 0x83 &&
        bytes[2] == op && int(bytes[3]) == size
}

FirstGlintRelocations(bytes: []u8, relocs: []masm_x64.Reloc, native_end: int, function_index: u32, code_index: u32): ?[4]u32 {
    kinds := [masm_x64.RelocKind.Imm32CodeObject, masm_x64.RelocKind.Imm32Function, masm_x64.RelocKind.ShimSlot,
        masm_x64.RelocKind.ShimSlot, masm_x64.RelocKind.ShimSlot, masm_x64.RelocKind.SharedStub,
        masm_x64.RelocKind.ShimSlot, masm_x64.RelocKind.Abs64Record]
    args := [code_index, function_index, masm.ShimId.TierCheck.Slot(), masm.ShimId.Interrupt.Slot(),
        masm.ShimId.StackRangeError.Slot(), masm.SharedStubId.EnterRay.Id(), masm.ShimId.DepthRangeError.Slot(), 0]
    if relocs.Len() != kinds.Len() || !InstGlintIndexMatches(bytes, relocs, code_index) {
        return none
    }
    var pcs: [4]u32 = [0; 4]
    var shim := 0
    var prev_end := 0
    for i in 0..kinds.Len() {
        site := relocs[i]
        at := int(site.at)
        end := at + site.kind.Width()
        limit := if site.kind == masm_x64.RelocKind.Abs64Record { bytes.Len() } else { native_end }
        if site.kind != kinds[i] || site.arg != args[i] || site.aux != 0 || at < prev_end || end > limit ||
            !FirstGlintRelocForm(site.kind, bytes[0..end], at, native_end, function_index) {
            return none
        }
        if site.kind == masm_x64.RelocKind.ShimSlot {
            pcs[shim] = Trunc[u32](end)
            shim += 1
        } else if site.kind == masm_x64.RelocKind.Abs64Record {
            // This artifact has a single pool word; Finish places it at the next 32-byte boundary.
            if end != bytes.Len() || at % 32 != 0 || at - native_end >= 32 {
                return none
            }
            for b in bytes[native_end..at] {
                if b != 0xCC {
                    return none
                }
            }
        }
        prev_end = end
    }
    return some(pcs)
}

FirstGlintRelocForm(kind: masm_x64.RelocKind, bytes: []u8, at: int, native_end: int, function_index: u32): bool {
    // The call's disp32 ends at its return PC. The EnterRay detour is a tail jump, so it has no return PC here.
    return match kind {
        .Imm32CodeObject { true } // Checked by InstGlintIndexMatches.
        .Imm32Function { at >= 1 && bytes[at - 1] == 0xBA && InstReadU32(bytes[at..]) == function_index }
        .ShimSlot { at >= 2 && bytes[at - 2] == 0xFF && bytes[at - 1] == 0x15 && InstReadU32(bytes[at..]) == 0 }
        .SharedStub { at >= 1 && bytes[at - 1] == 0xE9 && InstReadU32(bytes[at..]) == 0 }
        .Abs64Record { at >= native_end && at % 8 == 0 && InstReadU32(bytes[at..]) == 0 && InstReadU32(bytes[at + 4..]) == 0 }
        _ { false }
    }
}
