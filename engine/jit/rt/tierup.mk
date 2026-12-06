// Why: In-agent tier-up needs an entry helper that checks live verified Ray state, reserves a Glint code slot, and runs Glint compilation without panicking.
// What: TierUpGlint and TierUpGlintWithOptions.
// How: Reads the function entry's A/R frame bounds and verified Lumen record under an exclusive CodeTable loan and compiles with caller-supplied GlintCompileOptions.

import glint
import layout
import oct_front.lumen
import oct_heap.trusted
import tier

/// Prepares a Glint compile in the requesting agent, using its cluster's fixed options and reservation.
/// Lend the staged table that owns the live requested function. Keep the reservation and its cancellation
/// with that table until its install batch consumes it.
export TierUpGlint(
    a: &Arena,
    table: &trusted.CodeTable,
    request: &tier.TierCompileRequest,
    reservation: trusted.CodeObjectReservation,
    input: &glint.GlintCompileInput,
    emitters: glint.GlintLookup,
): layout.CompileError!glint.GlintCode from a {
    return try TierUpGlintWithOptions(
        a, table, request, reservation, input, emitters, glint.GlintCompileOptions.Default(),
    )
}

/// Prepares a Glint compile with explicit `glint.GlintCompileOptions` (such as `spectre_index_mask`).
export TierUpGlintWithOptions(
    a: &Arena,
    table: &trusted.CodeTable,
    request: &tier.TierCompileRequest,
    reservation: trusted.CodeObjectReservation,
    input: &glint.GlintCompileInput,
    emitters: glint.GlintLookup,
    options: glint.GlintCompileOptions,
): layout.CompileError!glint.GlintCode from a {
    index := request.function_index
    if input.function_index != index || input.code_object_index != reservation.Index() ||
        !table.HasCodeObjectReservation(reservation, trusted.CodeKindGlintFn) {
        fail layout.CompileError.Internal()
    }
    image := table.States().Verified(index) else {
        fail layout.CompileError.Verify()
    }
    entry := table.GetFunction(index) else {
        fail layout.CompileError.Verify()
    }
    if entry.Kind() != trusted.CodeKindRay {
        fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
    }
    record := lumen.ReadImage(a, image.Bytes()) else err {
        match err {
            OutOfMemory { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
            _ { fail layout.CompileError.Verify() }
        }
    }
    // The entry's A and R bound the VM frame that this prologue will fill.
    if entry.Arity() != record.param_count || entry.Regs() != record.reg_count {
        fail layout.CompileError.Verify()
    }
    return try glint.CompileGlintWithOptions(a, &record, input, emitters, none, options)
}
