// Why: Low-level JIT assembly offsets in oct_jit.layout must be verified against live Mk runtime structs in oct_heap.trusted.
// What: Tests checking CxNativeLimit, CxInterrupt, CodeTable record header offsets, and function-entry bitfields.
// How: Uses std.raw reads on live Agent, CodeTable, and Lumen image allocations to confirm layout constants match compiled struct fields.

import layout
import oct_base.sync
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.trusted
import std.raw

// What a live agent block holds at the poke displacements from its Cx: the record's own displacement and the two
// words read through `layout.CxNativeLimit` and `layout.CxInterrupt`.
struct PokeSeen {
    record: int
    limit: u64
    flag: u32
}

// Reads the poke words of `ag`'s block at the layout's displacements from its Cx.
PokeAtLayout(ag: &trusted.Agent): PokeSeen {
    var seen := PokeSeen(record: 0, limit: 0, flag: 0)
    unsafe "invariant: the Cx and the poke record are in the committed page of the live agent block ag views, and the words at CxNativeLimit and CxInterrupt from the Cx lie in that page's poke record, aligned to their widths, read once each while no other task can poke this unpublished block; established by: AgentBlock.NewUnpublished and Split in the caller" {
        c := Cast[int](raw.Addr(raw.Of(ag.Cx())))
        // The record's own address is private to oct_heap.trusted: the token's address
        // check, the record 16 bytes before the Cx, stands for it.
        seen.record = if ag.AgentPoke().Pairs(ag.Cx()) { trusted.PokeFromCx } else { 0 }
        seen.limit = raw.Read[u64](raw.FromAddr[u64](Cast[uint](c + layout.CxNativeLimit)))
        seen.flag = raw.Read[u32](raw.FromAddr[u32](Cast[uint](c + layout.CxInterrupt)))
    }
    return seen
}

test "rt layout: the poke words sit at CxNativeLimit and CxInterrupt from the Cx an agent block splits" {
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var ag := blk.Split()
    ag.SetStackLimit(0x0000_7FF0_1234_5000)
    before := PokeAtLayout(&ag)
    Assert(before.record == trusted.PokeFromCx && before.record == -Cast[int](trusted.BlockCxOffset))
    Assert(before.limit == 0x0000_7FF0_1234_5000 && before.limit == ag.NativeLimit() && before.flag == 0)

    // A poke sets both words: the flag bit, and native_limit to all ones.
    var s := sync.EngineSync.New()
    _ = ag.Defer(mut s, 2)
    after := PokeAtLayout(&ag)
    Assert(after.flag == 2 && after.limit == trusted.PokedNativeLimit && after.limit == ag.NativeLimit())
}

// Little-endian `n`-byte value at `off` of `b`.
LeAt(b: []u8, off: int, n: int): u64 {
    var v: u64 = 0
    for i in 0..n {
        v |= Cast[u64](b[off + i]) << Cast[u64](8 * i)
    }
    return v
}

// The image of a `kind` function with distinct header values: A 3, locals 4, R 9, length 2, name 0xA1B2_C3D4,
// source start 70000, source length 1234, strict, a body of one `Return`.
TestImage(a: &Arena, kind: lumen.FunctionKind): lumen.LumenError![]u8 from a {
    var cb := lumen.CodeBuilder.New(a, kind, 3)
    cb.SetFlags(lumen.FlagStrict | lumen.FlagUsesThis)
    cb.SetRegisters(4, 9)
    cb.SetLength(2)
    cb.SetMetadata(0xA1B2_C3D4, 70_000, 1234)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(0)][..])
    rec := try cb.Build()
    return try lumen.WriteImage(a, &rec)
}

test "rt layout: a written code record image holds each header field at the layout's offset" (sys: &System) {
    img := TestImage(sys.arena, lumen.FunctionKind.Normal).Must()
    Assert(LeAt(img, layout.ImageFlags, 2) == u64(lumen.FlagStrict | lumen.FlagUsesThis))
    Assert(LeAt(img, layout.ImageParams, 2) == 3)
    Assert(LeAt(img, layout.ImageLocals, 2) == 4)
    Assert(LeAt(img, layout.ImageRegs, 2) == 9)
    Assert(LeAt(img, layout.ImageLength, 2) == 2)
    Assert(LeAt(img, layout.ImageNameAtom, 4) == 0xA1B2_C3D4)
    Assert(LeAt(img, layout.ImageSourceStart, 4) == 70_000)
    Assert(LeAt(img, layout.ImageSourceLen, 4) == 1234)
    // The kind byte is followed by a zero byte, and tells two kinds apart.
    arrow := TestImage(sys.arena, lumen.FunctionKind.Arrow).Must()
    Assert(img[layout.ImageKind + 1] == 0 && img[layout.ImageKind] != arrow[layout.ImageKind])
    // The code section starts at ImageCode: the directory's first entry (the code) names it.
    Assert(LeAt(img, layout.ImageDir, 4) == Cast[u64](layout.ImageCode))
    Assert(img[layout.ImageCode] == ops.OpCode(ops.Op.Return))
}

test "rt layout: a function entry's A and R halfwords and kind nibble at the layout's offsets" {
    e := trusted.MakeFunctionEntry(trusted.CodeKindFnGlint, 0x1122_3344_5566_7788, 0x0ABC_DEF1, 0xA1B2, 0xC3D4)
    var kind: u8 = 0
    var arity: u16 = 0
    var regs: u16 = 0
    var addr: u64 = 0
    unsafe "invariant: e is a live local CodeTableEntry of 16 bytes, read only at offsets inside it, each aligned to its width; established by: the binding above" {
        base := raw.Addr(raw.Of(&e))
        kind = raw.Read[u8](raw.FromAddr[u8](base + Cast[uint](layout.CodeEntryKindWord)))
        arity = raw.Read[u16](raw.FromAddr[u16](base + Cast[uint](layout.CodeEntryArity)))
        regs = raw.Read[u16](raw.FromAddr[u16](base + Cast[uint](layout.CodeEntryRegs)))
        addr = raw.Read[u64](raw.FromAddr[u64](base + Cast[uint](layout.CodeEntryAddr)))
    }
    Assert((kind & 0xF) == trusted.CodeKindFnGlint && arity == 0xA1B2 && regs == 0xC3D4)
    Assert(arity == e.Arity() && addr == 0x1122_3344_5566_7788)
}
