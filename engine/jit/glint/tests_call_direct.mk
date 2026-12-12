// Why: Verifies machine-code guard ordering in `EmitGlintCallDirect` so shape checks precede closure reads and budget overlays precede code-table calls.
// What: `FindSeq4` and the `EmitGlintCallDirect` ordering proof test.
// How: Compiles a `CallUndefThis` function via `CompileGlint` and inspects raw x86-64 instruction byte offsets to prove `CxShapeTable` precedes `OffFunctionRealm` and `CxTierBudget` precedes `CxCodeTable`.

import layout
import masm
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem

// Finds the first byte sequence `[b0, b1, b2, b3]` inside `haystack`, or -1 if absent.
FindSeq4(haystack: []u8, b0: u8, b1: u8, b2: u8, b3: u8): int {
    if haystack.Len() < 4 {
        return -1
    }
    for i in 0..(haystack.Len() - 3) {
        if haystack[i] == b0 && haystack[i + 1] == b1 && haystack[i + 2] == b2 && haystack[i + 3] == b3 {
            return i
        }
    }
    return -1
}

// Machine-code guard ordering proof for `EmitGlintCallDirect`:
// - Loads `CxShapeTable` (`[r15 + 112]`) BEFORE reading `OffFunctionRealm` (`[r14 + rax*8 + 28]`), preventing
//   out-of-bounds cage reads when calling 16B/24B non-function objects (`({})()`).
// - Checks `CxTierBudget` (`[r15 + 96]`) overlay slot BEFORE loading `CxCodeTable` (`[r15 + 104]`) / calling `CallJs`,
//   so agent-owned Helios overlays bail to `CallGeneric` -> `entry_route_full` (preserving Win64 `xmm6..xmm15`).
test "O11 [B-2]/[B-4]: EmitGlintCallDirect checks CxShapeTable before closure realm and CxTierBudget overlay before CallJs" (sys: &System) {
    a := sys.arena
    input := DrvTestInput()
    var b := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 4)
    slot := b.AllocSlot(sem.SlotKind.Call).Must()
    args := [lumen.OpReg(0), lumen.OpReg(1), lumen.OpRegRun(2, 1), lumen.OpSlot(slot)]
    _ = b.Emit(ops.Op.CallUndefThis, &args).Must()
    ret := [lumen.OpReg(0)]
    _ = b.Emit(ops.Op.Return, &ret).Must()
    record := b.Build().Must()

    compiled := CompileGlint(a, &record, &input, DrvNoEmitter, some(DefaultGlintCallLookup)).Must()
    code := compiled.bytes[0..compiled.native_end]

    // `mov rcx, [r15 + disp8]` encodes as `49 8B 4F <disp8>` (REX.W+REX.B=0x49, opcode=0x8B, ModRM=0x4F [r15+disp8]).
    shape_load := FindSeq4(code, 0x49, 0x8B, 0x4F, Trunc[u8](layout.CxShapeTable))
    budget_load := FindSeq4(code, 0x49, 0x8B, 0x4F, Trunc[u8](layout.CxTierBudget))
    code_load := FindSeq4(code, 0x49, 0x8B, 0x4F, Trunc[u8](layout.CxCodeTable))
    // `mov edx, [r14 + rax*8 + 28]` encodes as `41 8B 54 C6 1C` (first 4 bytes `41 8B 54 C6` followed by `0x1C`).
    realm_load := FindSeq4(code, 0x41, 0x8B, 0x54, 0xC6)

    Assert(shape_load >= 0 && realm_load >= 0 && budget_load >= 0 && code_load >= 0)
    // ShapeTable instance_type guard strictly precedes reading closure realm at +28.
    Assert(shape_load < realm_load)
    // TierBudget overlay guard strictly precedes CodeTable Glint kind check and CallJs.
    Assert(realm_load < budget_load && budget_load < code_load)

    // A full entry can defer overlay selection until CallJs has reserved
    // its frame. It still requires a valid JS code entry first.
    opts := GlintCompileOptions(spectre_index_mask: false, abi: masm.ShimAbi.Win64, full_entry: true)
    live := CompileGlintWithOptions(a, &record, &input, DrvNoEmitter, some(DefaultGlintCallLookup), opts).Must()
    live_bytes := live.bytes[0..live.native_end]
    live_budget := FindSeq4(live_bytes, 0x49, 0x8B, 0x4F, Trunc[u8](layout.CxTierBudget))
    live_code := FindSeq4(live_bytes, 0x49, 0x8B, 0x4F, Trunc[u8](layout.CxCodeTable))
    Assert(live_code >= 0 && live_budget > live_code)
}
