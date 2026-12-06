// Why: Provides Spectre bounds-check index masking emitters for keyed array/typed-array accesses and `--dump=code` formatting.
// What: `GlintEmitKeyedGetElements`, `GlintEmitKeyedSetElements`, `GlintEmitKeyedGetTypedUint32`, `LookupGlintSpectreElements`, `LookupGlintSpectreTypedArray`, and `FormatGlintDumpCode`.
// How: Wraps `masm.Glint` keyed elements and `Uint32Array` loads/stores with `pow2_ceil(cap) - 1` index masking after bounds checks and prints mask site metadata for disassembly dumps.

import glint_gen
import oct_front.spectrum.ops
import masm

// Spectrum `RowGetKeyed` / `RowSetKeyed` operand slots (ops.mk).
const KeyedGetDstSlot: int = 0
const KeyedGetObjSlot: int = 1
const KeyedGetKeySlot: int = 2
const KeyedSetObjSlot: int = 0
const KeyedSetKeySlot: int = 1
const KeyedSetValSlot: int = 2

/// Emits a Glint `GetKeyed` elements fast path through the macro layer.
/// Guards object tag, non-zero index, PackedAny/HoleyAny, ElementsStore, and hole sentinel, then loads with ElemsStart and Spectre mask.
export GlintEmitKeyedGetElements(g: mut masm.Glint, args: masm.Operands) {
    d := g.Defer(u16(ops.OpCode(ops.Op.GetKeyed)), &args)
    g.LoadCell(masm.Gpr.Rax, args.cell[KeyedGetKeySlot])
    g.UnboxInt32(masm.Gpr.Rax, masm.Gpr.Rax, masm.Gpr.R8, d.entry)
    g.LoadCell(masm.Gpr.Rsi, args.cell[KeyedGetObjSlot])
    g.GuardObjectCagePtr(masm.Gpr.Rsi, masm.Gpr.Rsi, masm.Gpr.R8, d.entry)
    g.GuardElementsAnyStore(masm.Gpr.Rsi, masm.Gpr.Rsi, masm.Gpr.R8, d.entry)
    g.LoadElementTagged(masm.Gpr.R9, masm.Gpr.Rsi, masm.Gpr.Rax, masm.Gpr.Rdx, masm.Gpr.R8, masm.Gpr.Rcx, d.entry)
    g.GuardNotHole(masm.Gpr.R9, masm.Gpr.R8, d.entry)
    g.StoreCell(args.cell[KeyedGetDstSlot], masm.Gpr.R9)
    g.Bind(d.resume)
}

/// Emits a Glint `SetKeyed` elements fast path through the macro layer.
/// Guards object tag, non-zero index, PackedAny/HoleyAny, ElementsStore, and SATB pre-store barrier, then stores with ElemsStart and Spectre mask.
export GlintEmitKeyedSetElements(g: mut masm.Glint, args: masm.Operands) {
    d := g.Defer(u16(ops.OpCode(ops.Op.SetKeyed)), &args)
    g.LoadCell(masm.Gpr.Rax, args.cell[KeyedSetKeySlot])
    g.UnboxInt32(masm.Gpr.Rax, masm.Gpr.Rax, masm.Gpr.R8, d.entry)
    g.LoadCell(masm.Gpr.Rsi, args.cell[KeyedSetObjSlot])
    g.GuardObjectCagePtr(masm.Gpr.Rsi, masm.Gpr.Rsi, masm.Gpr.R8, d.entry)
    g.GuardElementsAnyStore(masm.Gpr.Rsi, masm.Gpr.Rsi, masm.Gpr.R8, d.entry)
    g.LoadCell(masm.Gpr.R9, args.cell[KeyedSetValSlot])
    g.GuardPreStoreBarrier(masm.Gpr.Rsi, masm.Gpr.R9, masm.Gpr.R8, d.entry)
    g.StoreElementTagged(masm.Gpr.Rsi, masm.Gpr.Rax, masm.Gpr.R9, masm.Gpr.Rdx, masm.Gpr.R8, masm.Gpr.Rcx, d.entry)
    g.Bind(d.resume)
}

/// Emits a Glint `GetKeyed` Uint32 typed-array fast path through the macro layer.
/// Guards Uint32Array + non-detached ArrayBuffer + backing Int32Store, bounds-checks + Spectre-masks, and rejects values >= 2^31 before BoxInt32.
export GlintEmitKeyedGetTypedUint32(g: mut masm.Glint, args: masm.Operands) {
    d := g.Defer(u16(ops.OpCode(ops.Op.GetKeyed)), &args)
    g.LoadCell(masm.Gpr.Rax, args.cell[KeyedGetKeySlot])
    g.UnboxInt32(masm.Gpr.Rax, masm.Gpr.Rax, masm.Gpr.R8, d.entry)
    g.LoadCell(masm.Gpr.Rsi, args.cell[KeyedGetObjSlot])
    g.GuardObjectCagePtr(masm.Gpr.Rsi, masm.Gpr.Rsi, masm.Gpr.R8, d.entry)
    g.GuardTypedUint32DataAndLen(masm.Gpr.Rsi, masm.Gpr.Rdx, masm.Gpr.Rsi, masm.Gpr.R8, masm.Gpr.R9, masm.Gpr.Rcx, d.entry)
    g.LoadTypedArray(
        masm.TypedArrayScalarKind.Uint32, masm.Gpr.R9, masm.Xmm.X0,
        masm.Gpr.Rsi, masm.Gpr.Rax, masm.Gpr.Rdx, masm.Gpr.R8, masm.Gpr.Rcx, d.entry,
    )
    g.GuardUint32Boxable(masm.Gpr.R9, d.entry)
    g.BoxInt32(masm.Gpr.R8, masm.Gpr.R9)
    g.StoreCell(args.cell[KeyedGetDstSlot], masm.Gpr.R8)
    g.Bind(d.resume)
}

/// Glint emitter lookup resolving keyed elements accesses through Spectre-aware macro paths and other ops via `glint_gen`.
export LookupGlintSpectreElements(op: ops.Op): ?GlintEmitter {
    return match op {
        .GetKeyed { some(GlintEmitKeyedGetElements) }
        .SetKeyed { some(GlintEmitKeyedSetElements) }
        _ { glint_gen.LookupGlintEmitter(op) }
    }
}

/// Glint emitter lookup resolving keyed reads as typed-array loads through Spectre-aware macro paths.
export LookupGlintSpectreTypedArray(op: ops.Op): ?GlintEmitter {
    return match op {
        .GetKeyed { some(GlintEmitKeyedGetTypedUint32) }
        .SetKeyed { some(GlintEmitKeyedSetElements) }
        _ { glint_gen.LookupGlintEmitter(op) }
    }
}

/// Formats a `--dump=code` summary including `spectre-index-mask` status and emitted mask sites.
export FormatGlintDumpCode(a: &Arena, code: &GlintCode): OutOfMemory!str from a {
    var out := List[u8].New(a)
    flag := if code.spectre_index_mask { "on" } else { "off" }
    header := try a.Fmt(
        "glint code_bytes={bytes} native_end={end} spectre-index-mask={flag} mask_sites={sites}\n",
        (bytes: code.bytes.Len(), end: code.native_end, flag: flag, sites: code.spectre_mask_sites.Len()),
    )
    for b in header.AsBytes() {
        try out.Push(b)
    }
    for i in 0..code.spectre_mask_sites.Len() {
        site := code.spectre_mask_sites[i]
        kind_str := if site.kind == masm.SpectreMaskKind.Const { "const" } else { "dynamic" }
        line := if site.kind == masm.SpectreMaskKind.Const {
            try a.Fmt(
                "  spectre_mask[{idx}] offset={off} kind={kind} reg={reg} cap={cap} mask=0x{mask:x}\n",
                (idx: i, off: site.offset, kind: kind_str, reg: u8(site.reg), cap: site.cap_const, mask: site.mask_const),
            )
        } else {
            try a.Fmt(
                "  spectre_mask[{idx}] offset={off} kind={kind} reg={reg}\n",
                (idx: i, off: site.offset, kind: kind_str, reg: u8(site.reg)),
            )
        }
        for b in line.AsBytes() {
            try out.Push(b)
        }
    }
    return str.From(out.Done()[..]) else { return "" }
}
