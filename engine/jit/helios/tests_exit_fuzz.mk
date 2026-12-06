// Why: Arbitrary or corrupted byte streams passed to the exit-descriptor decoder must never panic and any accepted descriptor must satisfy structural bounds.
// What: `ExitFuzzDesc`, `ExitFuzzSafe`, `ExitFuzzWalk`, `ExitFuzzSeed`, and 2 `test` blocks (the `exitdesc` fuzz target and a seed-mutation regression test).
// How: Decodes arbitrary byte slices into `ExitTable`, walks every descriptor frame/recipe/rematerialized object to verify exact byte bounds and safe recipe tags, and tests every truncation and single-byte mutation of `ExitFuzzSeed`.

import helios_ir
import std.testing

test "exitdesc" {
    testing.Fuzz(ExitFuzzDesc)
}

/// Fuzz target body of `exitdesc`: every descriptor of the stream decodes or is refused, and an accepted one keeps
/// the decoder's guarantees (`ExitFuzzWalk`).
ExitFuzzDesc(data: []u8) {
    t := ExitTable.Open(data) else {
        return
    }
    for i in 0..t.Count() {
        d := t.Descriptor(i) else {
            continue
        }
        // INVARIANT exitdesc-fuzz: a validated descriptor keeps exit_decode.mk's structural guarantees
        Assert(ExitFuzzWalk(&t, &d, data.Len()))
    }
}

// True when recipe `r` is one the shim reads with no check of its own: a save-area word that exists, a slot at or
// below the closure's, a non-negative constant index, a `Remat` id of the table, no `Keep` or `Arguments` outside
// a cell, and a read as the result.
ExitFuzzSafe(r: helios_ir.Recipe, nobjects: u32, cell: bool, result: bool): bool {
    return match r.tag {
        .Reg | .RegI32 | .RegU32 | .RegBit | .RegIdx | .Xmm { ExitSaveWordOf(r).IsSome() }
        .Slot | .SlotI32 | .SlotU32 | .SlotF64 | .SlotBit | .SlotIdx { r.at <= -3 }
        .Const { r.at >= 0 }
        .Remat { !result && r.at >= 0 && u64(nobjects) > Trunc[u64](i64(r.at)) }
        .Keep | .Arguments { cell }
        _ { true }
    }
}

// True when the cursors over validated descriptor `d` of a `len`-byte stream yield what its header says, every
// frame's pending register is one of its registers, the innermost one names a pending register exactly when there
// is a result, every recipe is `ExitFuzzSafe`, and the counts fit the stream.
ExitFuzzWalk(t: &ExitTable, d: &ExitDesc, len: int): bool {
    if u64(d.nframes) * 4 + u64(d.nobjects) * 2 + u64(d.nfields) > Trunc[u64](i64(len)) {
        return false
    }
    if d.has_result && !ExitFuzzSafe(d.result, d.nobjects, false, true) {
        return false
    }
    var fc := t.Frames(d)
    var frames: u32 = 0
    var pending := helios_ir.NoReg
    for {
        fr := fc.Next() else { break }
        frames += 1
        pending = fr.pending
        if pending != helios_ir.NoReg && (pending == 0 || pending > fr.nregs) {
            return false
        }
        var n: u32 = 0
        for {
            r := fc.Recipe() else { break }
            if !ExitFuzzSafe(r, d.nobjects, true, false) {
                return false
            }
            if fr.pending != helios_ir.NoReg && n == u32(helios_ir.FsThis) + fr.pending && r.tag != helios_ir.RecipeTag.Undefined {
                return false
            }
            if n == 1 && !(r.tag == helios_ir.RecipeTag.Const || (frames == 1 && r.tag == helios_ir.RecipeTag.Keep)) {
                return false
            }
            n += 1
        }
        if n != fr.nregs + 4 {
            return false
        }
    }
    if d.has_result != (pending != helios_ir.NoReg) {
        return false
    }
    var oc := t.Objects(d)
    var objects: u32 = 0
    var nfields: u32 = 0
    for {
        _ = oc.Next() else { break }
        objects += 1
        for {
            r := oc.Field() else { break }
            if !ExitFuzzSafe(r, d.nobjects, false, false) {
                return false
            }
            nfields += 1
        }
    }
    return frames == d.nframes && objects == d.nobjects && nfields == d.nfields
}

// The corpus seed `shared_delta_lazy_poll_remat` (written by the format's rules, independently of the encoder): an
// Int32 guard of two frames, a Shape guard as a delta on it, a lazy exit, a poll's all-`Keep` exit and an
// `Unreached` exit with two `Remat` objects naming each other.
const ExitFuzzSeed: [152]u8 = [
    5, 0, 0, 0, 24, 0, 0, 0, 60, 0, 0, 0, 78, 0, 0, 0, 102, 0, 0, 0, 117, 0, 0, 0,
    0, 0, 0, 0, 2, 0, 10, 3, 3, 4, 5, 3, 0, 0, 10, 3, 5, 7, 0, 7, 11, 1, 4, 0,
    2, 4, 5, 3, 1, 6, 9, 1, 11, 1, 16, 3, 5, 6, 1, 3, 0, 2, 0, 10, 3, 3, 1, 4,
    0, 2, 1, 12, 16, 4, 2, 255, 0, 0, 1, 10, 0, 0, 12, 2, 3, 4, 5, 3, 0, 12, 2, 2,
    0, 13, 6, 14, 7, 3, 0, 255, 0, 0, 1, 0, 2, 0, 2, 15, 15, 15, 15, 15, 15, 0, 18, 2,
    4, 1, 0, 20, 0, 3, 4, 5, 3, 0, 0, 18, 17, 0, 8, 13, 9, 15, 4, 100, 2, 17, 1, 3,
    5, 101, 2, 17, 0, 14, 12, 5,
]

test "L5-13 exitdesc: the corpus seed of every descriptor form decodes, and no cut or one-byte change panics" (sys: &System) {
    _ = sys
    seed := ExitFuzzSeed
    t := ExitTable.Open(seed[..]) else {
        Assert(false)
        return
    }
    Assert(t.Count() == 5)
    for i in 0..5 {
        d := t.Descriptor(i) else {
            Assert(false)
            return
        }
        Assert(ExitFuzzWalk(&t, &d, seed.Len()))
    }
    // The delta's last inner recipe is its one difference, `Xmm 4`; the one before it comes from the base.
    d1 := t.Descriptor(1) else {
        Assert(false)
        return
    }
    var fc := t.Frames(&d1)
    _ = fc.Next()
    _ = fc.Next()
    var last := helios_ir.Recipe(tag: helios_ir.RecipeTag.Undefined, reg: 0, kind: helios_ir.TagKind.Object, at: 0)
    var before := last
    for {
        r := fc.Recipe() else { break }
        before = last
        last = r
    }
    Assert(last.tag == helios_ir.RecipeTag.Xmm && last.reg == 4 && before.tag == helios_ir.RecipeTag.RegI32 && before.reg == 1)
    // Every prefix, and every byte replaced by 0xFF or incremented, decodes or is refused (the target's oracle).
    var buf: [152]u8 = ExitFuzzSeed
    for cut in 0..152 {
        ExitFuzzDesc(seed[0..cut])
    }
    for k in 0..152 {
        old := buf[k]
        buf[k] = 0xFF
        ExitFuzzDesc(buf[..])
        buf[k] = old +% 1
        ExitFuzzDesc(buf[..])
        buf[k] = old
    }
}
