// Why: Defines the binary wire format, constants, recipe validation rules, and LEB128 reader/writer primitives shared by exit encoding and decoding.
// What: `ExitFlagBase`, `ExitFlagResult`, `ExitNoKind`, `ExitValueConstant`, and internal `ExitPlace`, `ExitRecipeAllowed`, `ExitWriter`, and `ExitReader` helpers.
// How: Encodes headers, frame metadata, differing recipe gaps, and `Remat` object tables using canonical <=5-byte unsigned LEB128 varints and zigzag-signed stack slot offsets while enforcing slot/register/Keep placement bounds.

import helios_ir
import oct_heap.word

// Where a recipe stands in a descriptor.
enum ExitPlace: u8 {
    // A frame cell: a header recipe or a register's.
    Cell
    // The untagged argument count of the outer frame.
    OuterArgc
    // The untagged argument count of an inlined frame.
    InlinedArgc
    // A field of a `Remat` object.
    Field
    // The lazy exit's call result.
    Result
}

// True when recipe `r` may stand at `place` (the file comment's rules; a `Remat` id is checked against its object
// table by the reader). O(1).
ExitRecipeAllowed(r: helios_ir.Recipe, place: ExitPlace): bool {
    if !r.IsWellFormed() {
        return false
    }
    if place == ExitPlace.OuterArgc || place == ExitPlace.InlinedArgc {
        return r.tag == helios_ir.RecipeTag.Const || (place == ExitPlace.OuterArgc && r.tag == helios_ir.RecipeTag.Keep)
    }
    return match r.tag {
        .Slot | .SlotI32 | .SlotU32 | .SlotF64 | .SlotBit | .SlotIdx { r.at <= helios_ir.SlotClosure }
        .Keep | .Arguments { place == ExitPlace.Cell }
        .Remat { place != ExitPlace.Result }
        _ { true }
    }
}

/// Descriptor flag: the descriptor lists only the recipes that differ from its base's (delta encoding).
export const ExitFlagBase: u8 = 1

/// Descriptor flag: a lazy exit with a pending call result, whose recipe follows the frame count.
export const ExitFlagResult: u8 = 2

// Descriptor flag: the ledger site follows the kind; without it the site is the innermost frame's (code record,
// resume offset), which the descriptor holds already.
const ExitFlagSite: u8 = 4

/// The kind byte of an exit that sets no ledger bit and has no site: a post-call lazy exit or a poll's exit.
export const ExitNoKind: u8 = 0xFF

// The number of recipe tags (`RecipeTag` has 19 variants, 0 to 18).
const ExitRecipeTagCount: u8 = 19

// The most bytes a u32 varint takes.
const ExitVarintMax: int = 5

// True when two well-formed recipes encode identically (Remat operands are local to their allocation/descriptor).
ExitSameRecipe(x: helios_ir.Recipe, y: helios_ir.Recipe): bool {
    return x.tag == y.tag && x.reg == y.reg && x.kind == y.kind && x.at == y.at
}

/// A constant recipe for a tagged cell, result or field, rather than the untagged argc header. Reference constants
/// require a public-reference proof, which this producer does not yet supply.
export ExitValueConstant(f: &helios_ir.MachFunc, r: helios_ir.Recipe): ?helios_ir.MachConst {
    if r.tag != helios_ir.RecipeTag.Const || r.at < 0 || int(r.at) >= f.ConstCount() {
        return none
    }
    c := f.ConstAt(Trunc[u32](r.at))
    ok := match c.rep {
        .Tagged { word.IsInt32(c.bits) || word.IsValidBoxedDouble(c.bits) || (c.bits >= word.Undefined && c.bits <= word.ArgumentsMarker) }
        .Int32 | .Uint32 { true }
        .Float64 { word.IsValidBoxedDouble(c.bits) }
        .Bit { c.bits <= 1 }
        _ { false }
    }
    return if ok { some(c) } else { none }
}

// The size and mode of an in-place exit whose non-argc cells say Keep.
ExitKeepFits(keeps_cell: bool, all_keep: bool, nframes: u32, has_result: bool): bool {
    return !keeps_cell || (all_keep && nframes == 1 && !has_result)
}

// ---- Writing ----

// The most bytes one recipe takes: its tag, a varint and a kind byte.
const ExitRecipeMax: int = 2 + ExitVarintMax

// The most bytes a descriptor's header takes: flags and kind, the site, the base index or the object and field
// counts, the frame count and the result recipe.
const ExitHeadMax: int = 2 + 5 * ExitVarintMax + ExitRecipeMax

// The most bytes a frame header takes: code record, resume offset, pending register and register count.
const ExitFrameMax: int = 4 * ExitVarintMax

// A writer over a run the encoder sized for its worst case (the bounds above), so each byte is one store with no
// growth check; a write past the run would be a sizing bug of the encoder, a bounds panic, never a short descriptor.
view struct ExitWriter {
    buf: mut []u8
    at: int
}

// Appends one byte.
ExitWriter.Byte(mut self, c: u8) {
    self.buf[self.at] = c
    self.at += 1
}

// Appends `v` as a varint.
ExitWriter.Varint(mut self, v: u32) {
    var x := v
    for x >= 0x80 {
        self.Byte(Trunc[u8](x) | 0x80)
        x = x >> 7
    }
    self.Byte(Trunc[u8](x))
}

// The zigzag code of `n`: small magnitudes of either sign take small codes.
ExitZigzag(n: i32): u32 {
    return (Trunc[u32](n) << 1) ^ Trunc[u32](n >> 31)
}

// Appends recipe `r`, with a `Remat` operand renumbered through `obj_ids` (global id -> local id).
ExitWriter.Recipe(mut self, r: helios_ir.Recipe, obj_ids: []u32) {
    self.Byte(u8(r.tag))
    match r.tag {
        .Const { self.Varint(Trunc[u32](r.at)) }
        .Slot | .SlotI32 | .SlotU32 | .SlotF64 | .SlotBit { self.Varint(ExitZigzag(r.at)) }
        .SlotIdx {
            self.Varint(ExitZigzag(r.at))
            self.Byte(u8(r.kind))
        }
        .Reg | .RegI32 | .RegU32 | .RegBit | .Xmm { self.Byte(r.reg) }
        .RegIdx {
            self.Byte(r.reg)
            self.Byte(u8(r.kind))
        }
        .Remat { self.Varint(obj_ids[int(Trunc[u32](r.at))]) }
        _ {}
    }
}

// ---- Reading ----

// A bounds-checked reader over a byte range: every read past `end` or of a malformed varint sets `bad`, returns 0
// and stops further reads, so a decoder never panics on arbitrary bytes (G1) and checks `bad` once per unit.
struct ExitReader {
    pos: int
    end: int
    bad: bool
}

// A reader over `[pos, end)` of a stream.
ExitReaderAt(pos: int, end: int, len: int): ExitReader {
    return ExitReader(pos: pos, end: end, bad: pos < 0 || pos > end || end > len)
}

// One byte.
ExitReader.Byte(mut self, b: []u8): u8 {
    if self.bad || self.pos >= self.end {
        self.bad = true
        return 0
    }
    v := b[self.pos]
    self.pos += 1
    return v
}

// One varint of at most 5 bytes whose value fits a u32, in its shortest form: a last byte of 0 after a first one
// (a padded varint) is refused.
ExitReader.Varint(mut self, b: []u8): u32 {
    var v: u32 = 0
    var shift: u32 = 0
    for k in 0..ExitVarintMax {
        c := self.Byte(b)
        if self.bad {
            return 0
        }
        if (k == ExitVarintMax - 1 && c > 0x0F) || (k > 0 && c == 0) {
            self.bad = true
            return 0
        }
        v |= u32(c & 0x7F) << shift
        if c < 0x80 {
            return v
        }
        shift += 7
    }
    self.bad = true
    return 0
}

// One zigzag-coded i32.
ExitReader.Signed(mut self, b: []u8): i32 {
    z := self.Varint(b)
    return Trunc[i32](z >> 1) ^ (0 - Trunc[i32](z & 1))
}

// A `TagKind` byte (`ExitRecipeAllowed` checks it is a kind a cage index boxes with).
ExitReader.Kind(mut self, b: []u8): helios_ir.TagKind {
    k := self.Byte(b)
    if self.bad || int(k) >= helios_ir.TagKindCount {
        self.bad = true
        return helios_ir.TagKind.Object
    }
    return Cast[helios_ir.TagKind](k)
}

// One recipe standing at `place`. `nobjects` bounds a `Remat` id. Sets `bad` on an unknown tag, a short read, or a
// recipe `ExitRecipeAllowed` refuses there.
ExitReader.Recipe(mut self, b: []u8, nobjects: u32, place: ExitPlace): helios_ir.Recipe {
    var r := helios_ir.Recipe(tag: helios_ir.RecipeTag.Undefined, reg: 0, kind: helios_ir.TagKind.Object, at: 0)
    t := self.Byte(b)
    if self.bad || t >= ExitRecipeTagCount {
        self.bad = true
        return r
    }
    r.tag = Cast[helios_ir.RecipeTag](t)
    match r.tag {
        // A u32 past i32's range becomes negative here, which `ExitRecipeAllowed` refuses.
        .Const { r.at = Trunc[i32](self.Varint(b)) }
        .Slot | .SlotI32 | .SlotU32 | .SlotF64 | .SlotBit { r.at = self.Signed(b) }
        .SlotIdx {
            r.at = self.Signed(b)
            r.kind = self.Kind(b)
        }
        .Reg | .RegI32 | .RegU32 | .RegBit | .Xmm { r.reg = self.Byte(b) }
        .RegIdx {
            r.reg = self.Byte(b)
            r.kind = self.Kind(b)
        }
        .Remat {
            id := self.Varint(b)
            if id >= nobjects {
                self.bad = true
            }
            r.at = Trunc[i32](id)
        }
        _ {}
    }
    if !ExitRecipeAllowed(r, place) {
        self.bad = true
    }
    return r
}

// A little-endian u32 at `pos` of `b`, or none past its end.
ExitU32At(b: []u8, pos: int): ?u32 {
    if pos < 0 || pos > b.Len() - 4 {
        return none
    }
    return some(u32(b[pos]) | u32(b[pos + 1]) << 8 | u32(b[pos + 2]) << 16 | u32(b[pos + 3]) << 24)
}
