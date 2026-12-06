// Why: Ray's generated frame loop needs low-level helpers to decode constant pools, jump
// targets, and multi-byte Wide/ExtraWide operands from trusted bytecode images.
// What: RayRt, NoAtom, RayRt.Consts, RayRt.JumpTarget, RayRt.Const, RayRt.ConstAtom,
// ConstField, RayRt.Operand, and RayRt.SignedOperand.
// How: slices trusted image sections with bounds checks returning FallbackWord or none
// on invalid indexes instead of panicking.

import oct_base.bits
import oct_front.lumen
import oct_front.spectrum.sem
import oct_heap.word

/// The hand-written helpers Ray's generated frame loop calls (oct_front.spectrum/gens' ray.mk splices this type as
/// `$ray`, as it splices `Rt`): reading a constant from a function's trusted image and a wide operand.
export struct RayRt {}

// A constant entry's fields (oct_front.lumen's image.mk): the u64 payload at 0, the i32 payload at 8, `a` at 12 (an
// atom's id), the tag at 28.
const ConstInt32At: int = 8
const ConstAtomAt: int = 12
const ConstTagAt: int = 28

/// The atom id ConstAtom answers for an operand that names no atom constant (only a corrupt image has one): the one
/// "no atom" of the images (lumen.ImageNoAtom, the atoms ruling).
export const NoAtom: u32 = lumen.ImageNoAtom

/// The constants' section of the trusted image `img` (03 2.1, 2.7): constant k's entry is at k *
/// `lumen.ImageConstBytes`. Run resolves it once per frame entry, so `LdConst` reads no section directory. Empty
/// for a directory that does not fit `img`: the verifier passed the image, so only a corrupt one gives that (G1).
export RayRt.Consts(img: []u8): []u8 from img {
    dir := lumen.ImageDirOffset + 8 * lumen.ImageSecConsts
    off := bits.ReadU32LE(img, dir) else {
        return img[0..0]
    }
    count := bits.ReadU32LE(img, dir + 4) else {
        return img[0..0]
    }
    at := Cast[int](off)
    end := at + lumen.ImageConstBytes * Cast[int](count)
    if end > img.Len() {
        return img[0..0]
    }
    return img[at..end]
}

/// The target of Jump operand `i` (in Lumen order) of the instruction at `pc` of `code`, the running frame's verified
/// code array as Ray's loop holds it (a frame-form fallback's `code`, 03 3.1): `pc` plus the operand's offset, as the
/// arms' cases take it (03 2.2), decoded by Lumen's row-driven decoder, never by a table of this module. None when
/// `pc` holds no instruction whose operand `i` is a Jump, or the target is past `code`: the verifier passed every
/// jump (LV2, LV3), so only a corrupt frame gives that (G1). Every read is a bounds-checked read of `code`, so a
/// wrong slice gives a wrong answer or none, never a read outside it.
export RayRt.JumpTarget(code: []u8, pc: u32, i: int): ?u32 {
    ins := lumen.DecodeInstruction(code, pc) else {
        return none
    }
    if i < 0 || i >= Cast[int](ins.operand_count) || ins.operands[i].kind != sem.OperandKind.Jump {
        return none
    }
    target := pc +% bits.I32Bits(Trunc[i32](ins.operands[i].val))
    if Cast[int](target) >= code.Len() {
        return none
    }
    return some(target)
}

/// Constant `k` of a constants' section (`Consts`) as a value word: a double, an int32, or a String constant (an atom
/// the agent interned before the image was published, ScriptEvaluation's AtomMap). Any other kind (BigInts and the
/// rest arrive with their runtime rows), or an index past the section, is the Fallback word, so the op's case fails
/// to its fallback (the verifier's LV checks keep `k` in the pool). The number kinds come first and the rest is out of
/// line (ColdConst), so the hot numeric load is the arm it was before strings.
export RayRt.Const(consts: []u8, k: u32): word.Value {
    at := lumen.ImageConstBytes * Cast[int](k)
    tag := consts.Get(at + ConstTagAt) else {
        return sem.FallbackWord
    }
    return match lumen.ConstTagFromU8(*tag) {
        some(lumen.ConstTag.Double) {
            payload := bits.ReadU64LE(consts, at) else {
                return sem.FallbackWord
            }
            word.Box(f64.FromBits(payload))
        }
        some(lumen.ConstTag.Int32) {
            payload := bits.ReadU32LE(consts, at + ConstInt32At) else {
                return sem.FallbackWord
            }
            word.BoxInt32(bits.U32AsI32(payload))
        }
        _ { ColdConst(consts, at, *tag) }
    }
}

// True when tag byte `b` is `tag`'s.
IsTag(b: u8, tag: lumen.ConstTag): bool {
    return b == lumen.ConstTagToU8(tag)
}

// Const's other kinds, of the entry at `at` whose tag byte is `tag`: an atom constant is its String, the atom's
// string cell (T14), with no allocation; anything else, and an atom constant naming no agent atom (NoAtom, or the 0
// of an image made without an AtomMap), is the Fallback word.
ColdConst(consts: []u8, at: int, tag: u8): word.Value {
    if !IsTag(tag, lumen.ConstTag.Atom) {
        return sem.FallbackWord
    }
    a := bits.ReadU32LE(consts, at + ConstAtomAt) else {
        return sem.FallbackWord
    }
    // 0 is no cell (V2): an image whose literal names no atom.
    if a == NoAtom || a == 0 {
        return sem.FallbackWord
    }
    return word.EncodeStringUnchecked(a)
}

/// The atom id of atom constant `k` of a constants' section (`Consts`), what a value-form fallback gets for an atom
/// operand (03 3.1). NoAtom for an index past the section or an entry that is not an atom: the verifier passed the
/// operand's constant kind (LV checks), so only a corrupt image gives that, and the fallback fails it (G1).
export RayRt.ConstAtom(consts: []u8, k: u32): u32 {
    return ConstField(consts, k, lumen.ConstTag.Atom)
}

/// The `a` field of constant `k` of a constants' section when its kind is `tag` (an atom's id, a Function constant's
/// function index): NoAtom past the section or for another kind, which only a corrupt image gives (G1).
export ConstField(consts: []u8, k: u32, tag: lumen.ConstTag): u32 {
    at := lumen.ImageConstBytes * Cast[int](k)
    t := consts.Get(at + ConstTagAt) else {
        return NoAtom
    }
    if !IsTag(*t, tag) {
        return NoAtom
    }
    return bits.ReadU32LE(consts, at + ConstAtomAt) else { NoAtom }
}

/// The unsigned operand of `unit` bytes (2 or 4, from a Wide or ExtraWide prefix; 03 2.2) at `at` in `code`,
/// little-endian.
export RayRt.Operand(code: []u8, at: u32, unit: u32): u32 {
    // INVARIANT LV2: the verifier passed every operand of every instruction as lying inside the code, and Ray runs
    // only verified images (LB7), so these reads are in bounds.
    lo := u32(code[at]) | (u32(code[at +% 1]) << 8)
    if unit == 2 {
        return lo
    }
    return lo | (u32(code[at +% 2]) << 16) | (u32(code[at +% 3]) << 24)
}

/// The signed operand (an Imm or a Jump) of `unit` bytes at `at` in `code`, sign-extended.
export RayRt.SignedOperand(code: []u8, at: u32, unit: u32): i32 {
    u := RayRt.Operand(code, at, unit)
    if unit == 2 {
        return i32(Trunc[i16](u))
    }
    return bits.U32AsI32(u)
}
