// Why: RayRt constant decoding and wide operand extraction must return exact values and
// handle truncated directories or out-of-bounds constants without panicking.
// What: unit test for RayRt.Consts, RayRt.Const, RayRt.Operand, and RayRt.SignedOperand.
// How: builds a small Lumen image with float, int32, string, and atom constants plus
// multi-byte operands and checks valid and out-of-range reads.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.word

test "RayRt: the constants' section once per image, a constant's value word, and the wide operands" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var cb := lumen.CodeBuilder.New(&a, lumen.FunctionKind.Normal, 0)
    cb.SetFlags(lumen.FlagStrict)
    cb.SetRegisters(1, 1)
    kd := cb.consts.AddFloat(-2.5).Must()
    ki := cb.consts.AddInt32(-7).Must()
    ks := cb.consts.AddString("s").Must()
    ka := cb.consts.AddAtom(77, "a").Must()
    _ = cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    rec := cb.Build().Must()
    img := lumen.WriteImage(&a, &rec).Must()

    consts := RayRt.Consts(img)
    Assert(consts.Len() == 4 * lumen.ImageConstBytes)
    Assert(RayRt.Const(consts, kd) == word.Box(-2.5))
    Assert(RayRt.Const(consts, ki) == word.BoxInt32(-7))
    // A String constant naming no agent atom (an image made without an AtomMap), and an index past the section, fail
    // the case to its fallback.
    Assert(RayRt.Const(consts, ks) == sem.FallbackWord)
    // An atom constant is its String, the atom's cell, with no allocation (ScriptEvaluation's AtomMap).
    Assert(RayRt.Const(consts, ka) == word.EncodeStringUnchecked(77))
    Assert(RayRt.Const(consts, 4) == sem.FallbackWord && RayRt.Const(consts, 0xFFFF_FFFF) == sem.FallbackWord)
    // A directory that does not fit the image gives no constants, never a panic (G1).
    Assert(RayRt.Consts(img[0..lumen.ImageDirOffset]).Len() == 0)

    // Wide operands, little-endian, unsigned and sign-extended at 2 and 4 bytes.
    code: [6]u8 = [0, 0x34, 0xF2, 0xFF, 0xFF, 0]
    Assert(RayRt.Operand(code[..], 1, 2) == 0xF234 && RayRt.SignedOperand(code[..], 1, 2) == -3532)
    Assert(RayRt.Operand(code[..], 2, 4) == 0x00FF_FFF2 && RayRt.SignedOperand(code[..], 1, 4) == -3532)
}
