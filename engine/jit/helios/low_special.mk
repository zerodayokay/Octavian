// Direct Helios IR lowering for hot Spectrum ops whose `Sem` definitions are stubs (`O12A`, `12 5.7`):
//   - Constants: `LdHole`, `LdConst` (Int32, canonical Double, public Atom `ConstIndex32`)
//   - Globals (`EX8`/`VC7`): `GetGlobal` (constant-fold or `LoadGlobal`), `SetGlobal` (`StoreGlobal`), `TypeOfGlobal`
//   - Calls & Construct: `Call`, `CallUndefThis` (`CallFast` host/JS or `CallJs`), `New` (`ConstructJs`)
//   - Allocations: `NewObject` (`AllocObject` for O2 PEA), `NewArray`, `NewArrayFromRun`
//   - Closures, cells & TDZ (`CL1`/`CL3`): `LdNewTarget`, `NewCell`, `LdLocalCell`, `StLocalCell`,
//     `LdLocalCellChecked`, `StLocalCellChecked`, `CheckTdz`, `LdCapture`, `LdCell`, `StCell`,
//     `LdCellChecked`, `StCellChecked`

import helios_ir
import layout
import oct_exec.builtins.table
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.protector
import oct_object.realm
import oct_object.string

/// Synthetic host-fast entry id for direct Helios O2 `RegExp.prototype.{exec,test}` dispatch (`W2C`).
export const LowHostRegExpDirect: u32 = 0x5258_0001
/// Synthetic host-fast entry id for direct Helios O2 WebAssembly Exported Function dispatch (`W1L`).
export const LowHostWasmDirect: u32 = 0x5741_534D
/// High-bit tag in `CallFast` host-fast entry id marking direct user-prototype `GetNamed` dispatch (`W4B`).
/// Low 14 bits (`LowHostProtoSlotMask`) name the direct-mapped `RayIcCache.props` site slot.
export const LowHostProtoBit: u32 = 0x4000_0000
/// Bitmask extracting the `RayIcCache.props` slot from a `LowHostProtoBit` host-fast entry id (`W4B`).
export const LowHostProtoSlotMask: u32 = 0x3FFF

/// Resolved metadata for unmodified `%String.prototype%.charCodeAt` derived directly from `oct_exec.builtins.table` (`W4B`).
struct LowCharCodeAtMeta {
    valid: bool
    prop_count: u16
    slot: u32
    byte_off: u64
    fn_index: u32
}

/// Computes `%String.prototype%`'s property count, `charCodeAt` inline slot/offset, and `CodeTable` native `fn_index`
/// directly from `table.Intrinsics` and `table.Props` (zero hardcoded indices; matches `gens.EmitInstaller` order).
LowStringCharCodeAtMeta(): LowCharCodeAtMeta {
    var native_idx: u32 = 0
    for row in table.Intrinsics {
        match row.form {
            .Function(call: _) { native_idx = native_idx +% 1 }
            _ {}
        }
    }
    var sp_count: u16 = 0
    var found := false
    var cc_slot: u32 = 0
    var cc_fn_index: u32 = 0
    for row in table.Props {
        if row.holder == realm.IntrinsicId.StringProto {
            if !found {
                match row.prop.key {
                    .Name(name) {
                        if name == "charCodeAt" {
                            found = true
                            cc_slot = u32(sp_count)
                            cc_fn_index = native_idx
                        }
                    }
                    _ {}
                }
            }
            sp_count = sp_count +% 1
        }
        match row.prop.value {
            .Method(call: _) { native_idx = native_idx +% 1 }
            .Accessor(get, set) {
                if get.IsSome() {
                    native_idx = native_idx +% 1
                }
                if set.IsSome() {
                    native_idx = native_idx +% 1
                }
            }
            _ {}
        }
    }
    if !found || sp_count == 0 || sp_count > 64 {
        return LowCharCodeAtMeta(valid: false, prop_count: 0, slot: 0, byte_off: 0, fn_index: 0)
    }
    return LowCharCodeAtMeta(
        valid: true,
        prop_count: sp_count,
        slot: cc_slot,
        byte_off: cell.InlineSlotOffset(1, cc_slot),
        fn_index: cc_fn_index,
    )
}

// True when `w` is a J5-admissible primitive constant word (`Int32`, canonical `Double`, or special).
LowIsJ5Primitive(w: word.Value): bool {
    return word.IsInt32(w) || word.IsSpecial(w) || word.IsValidBoxedDouble(w)
}

// Dispatches direct hot-op lowering for ops without `SemData` fast cases (plus `LdConst`, `Call`, `CallUndefThis`).
// Returns true when the bytecode has been completely lowered; false falls through to `SemData` or generic lowering.
LowSpecialOp[S: LowSource, V: ValidityCells](st: mut LowState, src: &S, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    return match ins.op {
        ops.Op.LdHole { try LowEmitLdHole(b, g, ins) }
        ops.Op.LdConst { try LowEmitLdConst(src, b, g, ins) }
        ops.Op.GetGlobal | ops.Op.TypeOfGlobal { try LowEmitGetGlobal(src, b, g, cells, ins) }
        ops.Op.SetGlobal { try LowEmitSetGlobal(src, b, g, cells, ins) }
        ops.Op.Call { try LowEmitCallOp(st, src, b, g, cells, ins, true) }
        ops.Op.CallUndefThis { try LowEmitCallOp(st, src, b, g, cells, ins, false) }
        ops.Op.New { try LowEmitNewOp(st, b, g, ins) }
        ops.Op.NewObject { try LowEmitNewObject(src, b, g, ins) }
        ops.Op.NewArray { try LowEmitNewArray(b, g, ins) }
        ops.Op.NewArrayFromRun { try LowEmitNewArrayFromRun(b, g, cells, ins) }
        ops.Op.LdNewTarget { try LowEmitLdNewTarget(b, ins) }
        ops.Op.NewCell { try LowEmitNewCell(b, g, ins) }
        ops.Op.LdLocalCell { try LowEmitLdLocalCell(b, g, ins, false) }
        ops.Op.LdLocalCellChecked { try LowEmitLdLocalCell(b, g, ins, true) }
        ops.Op.StLocalCell { try LowEmitStLocalCell(b, g, ins, false) }
        ops.Op.StLocalCellChecked { try LowEmitStLocalCell(b, g, ins, true) }
        ops.Op.CheckTdz { try LowEmitCheckTdz(b, g, ins) }
        ops.Op.LdCapture { try LowEmitLdCapture(b, g, ins) }
        ops.Op.LdCell { try LowEmitLdCell(b, g, ins, false) }
        ops.Op.LdCellChecked { try LowEmitLdCell(b, g, ins, true) }
        ops.Op.StCell { try LowEmitStCell(b, g, ins, false) }
        ops.Op.StCellChecked { try LowEmitStCell(b, g, ins, true) }
        ops.Op.StrictEq { try LowEmitStrictEq(st, b, g, ins, false) }
        ops.Op.StrictNe { try LowEmitStrictEq(st, b, g, ins, true) }
        ops.Op.ToPropertyKey { try LowEmitToPropertyKey(st, b, g, ins) }
        _ { false }
    }
}

// `ToPropertyKey d, s` (ECMA-262 7.1.21, PR1): Numbers, Strings, and Symbols pass through unchanged without
// allocating or calling runtime (`conversions.mk:596`); other values fall through to `CallGeneric`.
LowEmitToPropertyKey(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.operand_count != 2 {
        return false
    }
    src_v := try b.Reg(int(ins.operands[1].val))
    dest := Trunc[u32](ins.operands[0].val)
    if src_v != helios_ir.NoNode && int(src_v) < g.NodeCount() && !g.IsDead(src_v) {
        is_direct := match g.Op(src_v) {
            .BoxInt32 | .BoxUint32 | .BoxFloat64 { true }
            .BoxIndex {
                tk := Cast[helios_ir.TagKind](Trunc[u8](g.NodeAt(src_v).imm))
                tk == helios_ir.TagKind.String || tk == helios_ir.TagKind.Symbol
            }
            .ConstTagged {
                w := g.NodeAt(src_v).imm
                word.IsNumber(w) || word.IsString(w) || word.IsSymbol(w)
            }
            _ { false }
        }
        if is_direct {
            try b.SetReg(int(dest), src_v)
            return true
        }
    }
    blk := b.Block()
    t_num := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Number)), [src_v][..])
    t_str := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.String)), [src_v][..])
    t_sym := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Symbol)), [src_v][..])
    or1 := try g.Add(blk, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [t_num, t_str][..])
    ok := try g.Add(blk, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [or1, t_sym][..])
    fast_blk := try g.AddBlock()
    slow_blk := try g.AddBlock()
    _ = try g.SetBranch(blk, ok, fast_blk, slow_blk)
    st.preds.Clear()
    st.dest = dest
    try LowAddPred(st, fast_blk, src_v)
    b.SetBlock(slow_blk)
    try LowEmitGenericCall(st, b, g, ins, helios_ir.Op.CallGeneric, u64(ops.OpCode(ins.op)))
    try LowJoin(st, b, g)
    return true
}

// True when `n` is statically known to be an identity-compared JS value (`Undefined`, `Null`, `Boolean`,
// `Object`, `Symbol`) whose `IsStrictlyEqual` (ECMA-262 7.2.15) is exact 64-bit `TaggedEq` against any JS word
// (no NaN, no `-0 === +0`, no String/BigInt content comparison, no HTMLDDA effect on `===`).
LowIsStrictEqIdentityNode(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || g.IsDead(n) {
        return false
    }
    return match g.Op(n) {
        .ConstTagged {
            w := g.NodeAt(n).imm
            w == word.Undefined || w == word.Null || w == word.True || w == word.False ||
                word.IsObject(w) || word.IsSymbol(w)
        }
        .BoxBit { true }
        .BoxIndex {
            tk := Cast[helios_ir.TagKind](Trunc[u8](g.NodeAt(n).imm))
            tk == helios_ir.TagKind.Object || tk == helios_ir.TagKind.Symbol
        }
        _ { false }
    }
}

// Emits `BoxBit(invert ? !TaggedEq(a, rhs) : TaggedEq(a, rhs))` in `blk`.
LowEmitTaggedStrictBit(g: mut helios_ir.Graph, blk: helios_ir.BlockId, a: helios_ir.NodeId, rhs: helios_ir.NodeId, invert: bool): layout.CompileError!helios_ir.NodeId {
    var bit := try g.Add(blk, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [a, rhs][..])
    if invert {
        bit = try g.Add(blk, helios_ir.Op.BitNot, helios_ir.Rep.Bit, [bit][..])
    }
    return try g.Add(blk, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [bit][..])
}

// Lowers `StrictEq` / `StrictNe` (ECMA-262 7.2.15):
// 1. Static identity operand (`null`/`undefined`/`bool`/`Object`/`Symbol`): single `TaggedEq` (+ `BitNot`) + `BoxBit`,
//    zero branches and zero deopts (`O12B`, `W2C`).
// 2. Dynamic `FbAny` site: inline tagged fast path for `Object`/`Symbol`/`Boolean`/`Null`/`Undefined`, `Int32`/`Int32`,
//    and identical non-Double words (`a == b && !Double(a)`), falling back to `CallGeneric` only for `Number`/`String`/`BigInt`
//    pairs (preserving IEEE-754 `NaN !== NaN`, `+0 === -0`, and String/BigInt content equality). Monomorphic numeric/string/bool
//    sites (`(prof.types & FbAny) == 0`) return `false` to keep Spectrum's specialized unboxed lowering.
LowEmitStrictEq(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, invert: bool): layout.CompileError!bool {
    if ins.operand_count != 4 {
        return false
    }
    dest := Trunc[u32](ins.operands[0].val)
    a := try b.Reg(int(ins.operands[1].val))
    rhs := try b.Reg(int(ins.operands[2].val))
    if LowIsStrictEqIdentityNode(&*g, a) || LowIsStrictEqIdentityNode(&*g, rhs) {
        boxed := try LowEmitTaggedStrictBit(g, b.Block(), a, rhs, invert)
        try b.SetReg(int(dest), boxed)
        return true
    }
    slot := Trunc[u32](ins.operands[3].val)
    prof := b.input.Profile(slot)
    if (prof.types & sem.FbAny) == 0 {
        return false
    }
    blk := b.Block()
    a_num := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Number)), [a][..])
    a_str := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.String)), [a][..])
    a_big := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.BigInt)), [a][..])
    a_ns := try g.Add(blk, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [a_num, a_str][..])
    a_val := try g.Add(blk, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [a_ns, a_big][..])

    val_a_blk := try g.AddBlock()
    fast_a_blk := try g.AddBlock()
    _ = try g.SetBranch(blk, a_val, val_a_blk, fast_a_blk)

    st.preds.Clear()
    st.dest = dest
    // Fast arm 1: `a` is Object / Symbol / Boolean / Null / Undefined -> exact 64-bit `TaggedEq`.
    fast_a_res := try LowEmitTaggedStrictBit(g, fast_a_blk, a, rhs, invert)
    try LowAddPred(st, fast_a_blk, fast_a_res)

    // `a` is Number / String / BigInt: if `rhs` is Object / Symbol / Boolean / Null / Undefined, types differ -> constant.
    b_num := try g.AddImm(val_a_blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Number)), [rhs][..])
    b_str := try g.AddImm(val_a_blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.String)), [rhs][..])
    b_big := try g.AddImm(val_a_blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.BigInt)), [rhs][..])
    b_ns := try g.Add(val_a_blk, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [b_num, b_str][..])
    b_val := try g.Add(val_a_blk, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [b_ns, b_big][..])

    both_val_blk := try g.AddBlock()
    diff_blk := try g.AddBlock()
    _ = try g.SetBranch(val_a_blk, b_val, both_val_blk, diff_blk)

    diff_res := try LowWord(g, diff_blk, if invert { word.True } else { word.False })
    try LowAddPred(st, diff_blk, diff_res)

    // Both operands are Number / String / BigInt: handle `Int32 === Int32` and identical non-Double bits inline.
    a_i32 := try g.AddImm(both_val_blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), [a][..])
    b_i32 := try g.AddImm(both_val_blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), [rhs][..])
    both_i32 := try g.Add(both_val_blk, helios_ir.Op.BitAnd, helios_ir.Rep.Bit, [a_i32, b_i32][..])
    eq_bits := try g.Add(both_val_blk, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [a, rhs][..])
    a_dbl := try g.AddImm(both_val_blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Double)), [a][..])
    not_dbl := try g.Add(both_val_blk, helios_ir.Op.BitNot, helios_ir.Rep.Bit, [a_dbl][..])
    same_non_dbl := try g.Add(both_val_blk, helios_ir.Op.BitAnd, helios_ir.Rep.Bit, [eq_bits, not_dbl][..])
    fast_val := try g.Add(both_val_blk, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [both_i32, same_non_dbl][..])

    fast_val_blk := try g.AddBlock()
    slow_blk := try g.AddBlock()
    _ = try g.SetBranch(both_val_blk, fast_val, fast_val_blk, slow_blk)

    fast_val_bit := if invert {
        try g.Add(fast_val_blk, helios_ir.Op.BitNot, helios_ir.Rep.Bit, [eq_bits][..])
    } else {
        eq_bits
    }
    fast_val_res := try g.Add(fast_val_blk, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [fast_val_bit][..])
    try LowAddPred(st, fast_val_blk, fast_val_res)

    b.SetBlock(slow_blk)
    try LowEmitGenericCall(st, b, g, ins, helios_ir.Op.CallGeneric, u64(ops.OpCode(ins.op)))
    try LowJoin(st, b, g)
    return true
}

// `LdHole d`: loads the TDZ hole sentinel word (J5 special primitive).
LowEmitLdHole(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.operand_count != 1 {
        return false
    }
    n := try LowWord(g, b.Block(), word.Hole)
    try b.SetReg(int(ins.operands[0].val), n)
    return true
}

// `LdConst d, k`: lowers Int32, canonical Double (J5/V1), and public interned string Atoms (`ConstIndex32` +
// `Builder.AddConstRef` for J5). Other constant kinds stay generic.
LowEmitLdConst[S: LowSource](src: &S, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.operand_count != 2 || ins.operands[1].val < 0 {
        return false
    }
    ent := b.Record().consts.Get(Trunc[u32](ins.operands[1].val)) else { return false }
    blk := b.Block()
    dest := int(ins.operands[0].val)
    match ent.tag {
        .Int32 {
            n := try LowWord(g, blk, word.BoxInt32(ent.i32_val))
            try b.SetReg(dest, n)
            return true
        }
        .Double {
            // J5/V1: canonicalize NaN via `word.Box` so every ConstTagged double is valid.
            w := word.Box(f64.FromBits(ent.u64_val))
            n := try LowWord(g, blk, w)
            try b.SetReg(dest, n)
            return true
        }
        .Atom {
            pub_idx := src.PublicAtom(ent.u32_a) else { return false }
            try b.AddConstRef(pub_idx)
            idx_n := try g.AddImm(blk, helios_ir.Op.ConstIndex32, helios_ir.Rep.Index32, u64(pub_idx), helios_ir.NoInputs)
            str_n := try g.AddImm(blk, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.String)), [idx_n][..])
            try b.SetReg(dest, str_n)
            return true
        }
        _ { return false }
    }
}

// Resolves a global op's key atom from `rec.consts` operand `idx`.
LowGlobalKeyAtom(b: &Builder, const_idx: i64): ?u32 {
    if const_idx < 0 {
        return none
    }
    ent := b.Record().consts.Get(Trunc[u32](const_idx)) else { return none }
    if ent.tag != lumen.ConstTag.Atom || ent.u32_a == 0 {
        return none
    }
    return some(ent.u32_a)
}

// True when `b.Record()` contains any `SetGlobal` bytecode writing `key_atom` (`W2C`).
// Prevents constant-folding a `GlobalCellState.Constant` global that this function itself will mutate
// (e.g. cold OSR loops that mutate a `var` global after the loop body, avoiding guaranteed VC7 deopt).
LowFunctionMutatesGlobal(b: &Builder, key_atom: u32): bool {
    rec := b.Record()
    code := rec.code.Items()
    var pc: u32 = 0
    for int(pc) < code.Len() {
        ins := lumen.DecodeInstruction(code, pc) else { return false }
        if ins.len == 0 {
            return false
        }
        if ins.op == ops.Op.SetGlobal && ins.operand_count >= 1 {
            if a := LowGlobalKeyAtom(b, ins.operands[0].val) {
                if a == key_atom {
                    return true
                }
            }
        }
        pc +%= ins.len
    }
    return false
}

// `GetGlobal d, k, f` and `TypeOfGlobal d, k, f` (`EX8`/`VC7`): constant-folds J5 primitives guarded by a live VC7
// validity cell (`b.AddDep`), or emits `Op.LoadGlobal(slot)` (`LocSet.Globals()`) for stable `global_dict` slots.
LowEmitGetGlobal[S: LowSource, V: ValidityCells](src: &S, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.operand_count != 3 {
        return false
    }
    key_atom := LowGlobalKeyAtom(&*b, ins.operands[1].val) else { return false }
    info := src.GlobalInfo(b.FnIndex(), b.Pc(), key_atom) else { return false }
    if info.state == protector.GlobalCellState.Uninitialized {
        return false
    }
    dest := int(ins.operands[0].val)
    blk := b.Block()
    var val := helios_ir.NoNode
    has_valid_dep := info.validity_cell != protector.InvalidCellId &&
        cells.Holds(Assumption(cluster: false, cell: info.validity_cell))
    mutated_here := LowFunctionMutatesGlobal(&*b, key_atom)
    if info.state == protector.GlobalCellState.Constant && !mutated_here && has_valid_dep && LowIsJ5Primitive(info.const_val) {
        try b.AddDep(Assumption(cluster: false, cell: info.validity_cell))
        val = try LowWord(g, blk, info.const_val)
    } else if !info.is_scope && (info.non_configurable || has_valid_dep) {
        // Non-configurable `global_dict` data slots cannot be deleted, turned into accessors, or shadowed
        // by lexical bindings (ECMA-262 19.2.1.3). When this function itself mutates the global via `SetGlobal`,
        // omit the `Constant`/`ConstantType` VC7 dep so mutating it does not invalidate the compiled code.
        if has_valid_dep && !(info.non_configurable && mutated_here) {
            try b.AddDep(Assumption(cluster: false, cell: info.validity_cell))
        }
        val = try g.AddImm(blk, helios_ir.Op.LoadGlobal, helios_ir.Rep.Tagged, u64(info.slot), helios_ir.NoInputs)
        try g.SetLocs(val, helios_ir.LocSet.Globals())
    } else {
        return false
    }
    if ins.op == ops.Op.TypeOfGlobal {
        ty := try g.Add(blk, helios_ir.Op.TypeOf, helios_ir.Rep.Tagged, [val][..])
        try g.SetLocs(ty, helios_ir.LocSet.Unknown())
        try b.SetReg(dest, ty)
        return true
    }
    try b.SetReg(dest, val)
    return true
}

// Maps a `GlobalValueKind` to its required `helios_ir.TagKind` and `CheckKind` for `ConstantType` `SetGlobal` (`[B-6]`).
LowGlobalKindGuard(vk: protector.GlobalValueKind): ?(tag: helios_ir.TagKind, chk: helios_ir.CheckKind) {
    return match vk {
        .Int32 { some((tag: helios_ir.TagKind.Int32, chk: helios_ir.CheckKind.Int32)) }
        .Double { some((tag: helios_ir.TagKind.Double, chk: helios_ir.CheckKind.Number)) }
        .Boolean { some((tag: helios_ir.TagKind.Boolean, chk: helios_ir.CheckKind.CaseMiss)) }
        .Undefined { some((tag: helios_ir.TagKind.Undefined, chk: helios_ir.CheckKind.CaseMiss)) }
        .Null { some((tag: helios_ir.TagKind.Null, chk: helios_ir.CheckKind.CaseMiss)) }
        .String { some((tag: helios_ir.TagKind.String, chk: helios_ir.CheckKind.String)) }
        .Symbol { some((tag: helios_ir.TagKind.Symbol, chk: helios_ir.CheckKind.Symbol)) }
        .BigInt { some((tag: helios_ir.TagKind.BigInt, chk: helios_ir.CheckKind.BigInt)) }
        .Object { some((tag: helios_ir.TagKind.Object, chk: helios_ir.CheckKind.Object)) }
        _ { none }
    }
}

// `SetGlobal k, v, f` (`EX8`/`VC7`, `[B-6]`): emits `Op.StoreGlobal(slot)` (`StoreBarrier`, `LocSet.Globals()`) ONLY
// when the cell is a writable, non-configurable `ConstantType` `global_dict` cell with a LIVE VC7 `validity_cell`
// (registering `b.AddDep` so any `Redefine` making the binding read-only/accessor or any type generalization deopts),
// AND guards that `v` preserves the cell's `(value_kind, shape_id)`. `Mutable` cells without a writability validity
// cell stay on `CallGeneric`.
LowEmitSetGlobal[S: LowSource, V: ValidityCells](src: &S, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.operand_count != 3 {
        return false
    }
    key_atom := LowGlobalKeyAtom(&*b, ins.operands[0].val) else { return false }
    info := src.GlobalInfo(b.FnIndex(), b.Pc(), key_atom) else { return false }
    if info.is_scope || info.state != protector.GlobalCellState.ConstantType || !info.writable || !info.non_configurable {
        return false
    }
    if info.validity_cell == protector.InvalidCellId || !cells.Holds(Assumption(cluster: false, cell: info.validity_cell)) {
        return false
    }
    kg := LowGlobalKindGuard(info.value_kind) else { return false }
    if b.SiteHolds(kg.chk) {
        return false
    }
    if info.value_kind == protector.GlobalValueKind.Object && (info.shape_id == 0 || b.SiteHolds(helios_ir.CheckKind.Shape)) {
        return false
    }
    v := try b.Reg(int(ins.operands[1].val))
    try b.AddDep(Assumption(cluster: false, cell: info.validity_cell))
    try LowEmitCheck1(b, g, cells, kg.chk, helios_ir.Op.CheckTag, v, u64(u8(kg.tag)))
    if info.value_kind == protector.GlobalValueKind.Object {
        obj := try g.Add(b.Block(), helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [v][..])
        sh_extra := try g.AddExtra([info.shape_id][..])
        try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, obj, sh_extra)
    }
    n := try g.AddImm(b.Block(), helios_ir.Op.StoreGlobal, helios_ir.Rep.None, u64(info.slot), [v][..])
    try g.SetLocs(n, helios_ir.LocSet.Globals())
    try g.SetFlags(n, helios_ir.StoreBarrier)
    return true
}

// True when `n` is a `LoadField` from `LoadIntrinsic(RegExpProto)` (inline or overflow slot).
LowNodeFromRegExpProto(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || g.IsDead(n) {
        return false
    }
    var cur := n
    for _ in 0..2 {
        if g.Op(cur) != helios_ir.Op.Copy || g.InputCount(cur) != 1 {
            break
        }
        cur = g.Input(cur, 0)
        if cur == helios_ir.NoNode || int(cur) >= g.NodeCount() || g.IsDead(cur) {
            return false
        }
    }
    if g.Op(cur) != helios_ir.Op.LoadField || g.InputCount(cur) != 1 {
        return false
    }
    var base := g.Input(cur, 0)
    if base == helios_ir.NoNode || int(base) >= g.NodeCount() || g.IsDead(base) {
        return false
    }
    if g.Op(base) == helios_ir.Op.LoadField && g.NodeAt(base).imm == cage.OffOverflow && g.InputCount(base) == 1 {
        base = g.Input(base, 0)
        if base == helios_ir.NoNode || int(base) >= g.NodeCount() || g.IsDead(base) {
            return false
        }
    }
    if g.Op(base) != helios_ir.Op.UnboxIndex || g.InputCount(base) != 1 {
        return false
    }
    intr := g.Input(base, 0)
    if intr == helios_ir.NoNode || int(intr) >= g.NodeCount() || g.IsDead(intr) {
        return false
    }
    return g.Op(intr) == helios_ir.Op.LoadIntrinsic &&
        g.NodeAt(intr).imm == u64(realm.IntrinsicIndex(realm.IntrinsicId.RegExpProto))
}

// True when `callee` is loaded from `%RegExp.prototype%` (directly or along any arm of a 1-level `Phi`).
LowCalleeFromRegExpProto(g: &helios_ir.Graph, callee: helios_ir.NodeId): bool {
    if LowNodeFromRegExpProto(g, callee) {
        return true
    }
    if callee != helios_ir.NoNode && int(callee) < g.NodeCount() && !g.IsDead(callee) && g.Op(callee) == helios_ir.Op.Phi {
        for i in 0..g.InputCount(callee) {
            if LowNodeFromRegExpProto(g, g.Input(callee, i)) {
                return true
            }
        }
    }
    return false
}

// True when `n` is a `LoadField(UnboxIndex(LoadIntrinsic(StringProto)), slot_off)` (`W4B`).
LowNodeFromStringProtoSlot(g: &helios_ir.Graph, n: helios_ir.NodeId, slot_off: u64): bool {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || g.IsDead(n) {
        return false
    }
    var cur := n
    for _ in 0..2 {
        if g.Op(cur) != helios_ir.Op.Copy || g.InputCount(cur) != 1 {
            break
        }
        cur = g.Input(cur, 0)
        if cur == helios_ir.NoNode || int(cur) >= g.NodeCount() || g.IsDead(cur) {
            return false
        }
    }
    if g.Op(cur) != helios_ir.Op.LoadField || g.NodeAt(cur).imm != slot_off || g.InputCount(cur) != 1 {
        return false
    }
    base := g.Input(cur, 0)
    if base == helios_ir.NoNode || int(base) >= g.NodeCount() || g.IsDead(base) ||
        g.Op(base) != helios_ir.Op.UnboxIndex || g.InputCount(base) != 1 {
        return false
    }
    intr := g.Input(base, 0)
    if intr == helios_ir.NoNode || int(intr) >= g.NodeCount() || g.IsDead(intr) {
        return false
    }
    return g.Op(intr) == helios_ir.Op.LoadIntrinsic &&
        g.NodeAt(intr).imm == u64(realm.IntrinsicIndex(realm.IntrinsicId.StringProto))
}

// True when `callee` is loaded from `%String.prototype%.charCodeAt`'s exact inline slot (directly or via 1-level `Phi`).
LowCalleeFromStringProtoSlot(g: &helios_ir.Graph, callee: helios_ir.NodeId, slot_off: u64): bool {
    if LowNodeFromStringProtoSlot(g, callee, slot_off) {
        return true
    }
    if callee != helios_ir.NoNode && int(callee) < g.NodeCount() && !g.IsDead(callee) && g.Op(callee) == helios_ir.Op.Phi {
        for i in 0..g.InputCount(callee) {
            if LowNodeFromStringProtoSlot(g, g.Input(callee, i), slot_off) {
                return true
            }
        }
    }
    return false
}

// Inline `String.prototype.charCodeAt(i)` (ECMA-262 22.1.3.2; `W4B`):
//   1. `CheckFunction(callee, meta.fn_index)` guards against in-place `String.prototype.charCodeAt = customFn`.
//   2. Inline `TagTest(String)` on `this` and `TagTest(Int32)` on `idx`: non-String / non-Int32 branch to `CallJs` (0 deopt).
//   3. Unsigned `u32(idx) < u32(StringLength(s_idx))`: OOB / negative / EOF returns `word.CanonicalNaN` inline (0 deopt).
//   4. Inline `(LoadField:Int32(s_idx, cage.OffAux8) & string.FlagAscii) != 0`: ASCII strings execute `Op.StringCodeUnit`
//      (+ Spectre mask when enabled) + `BoxInt32`; non-ASCII WTF-8 strings branch to `CallJs` for exact UTF-16 code units.
LowEmitStringCharCodeAtCall[V: ValidityCells](
    st: mut LowState,
    b: mut Builder,
    g: mut helios_ir.Graph,
    cells: &V,
    callee: helios_ir.NodeId,
    this_n: helios_ir.NodeId,
    idx_v: helios_ir.NodeId,
    dest: u32,
    fn_index: u32,
): layout.CompileError!bool {
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Function, helios_ir.Op.CheckFunction, callee, u64(fn_index))
    blk := b.Block()
    t_str := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.String)), [this_n][..])
    t_i32 := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), [idx_v][..])
    fast_tags := try g.Add(blk, helios_ir.Op.BitAnd, helios_ir.Rep.Bit, [t_str, t_i32][..])

    fast_blk := try g.AddBlock()
    slow_blk := try g.AddBlock()
    _ = try g.SetBranch(blk, fast_tags, fast_blk, slow_blk)

    st.preds.Clear()
    st.dest = dest

    s_idx := try g.Add(fast_blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [this_n][..])
    idx_i := try g.Add(fast_blk, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [idx_v][..])
    slen := try g.Add(fast_blk, helios_ir.Op.StringLength, helios_ir.Rep.Int32, [s_idx][..])
    try g.SetLocs(slen, helios_ir.LocSet.Empty())
    idx_u := try g.Add(fast_blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [idx_i][..])
    len_u := try g.Add(fast_blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [slen][..])
    inb := try g.Add(fast_blk, helios_ir.Op.Uint32Lt, helios_ir.Rep.Bit, [idx_u, len_u][..])

    inb_blk := try g.AddBlock()
    oob_blk := try g.AddBlock()
    _ = try g.SetBranch(fast_blk, inb, inb_blk, oob_blk)

    nan_w := try LowWord(g, oob_blk, word.CanonicalNaN)
    try LowAddPred(st, oob_blk, nan_w)

    aux_w := try g.AddImm(inb_blk, helios_ir.Op.LoadField, helios_ir.Rep.Int32, cage.OffAux8, [s_idx][..])
    try g.SetLocs(aux_w, helios_ir.LocSet.Empty())
    k_asc := try g.AddImm(inb_blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(string.FlagAscii), helios_ir.NoInputs)
    asc_bits := try g.Add(inb_blk, helios_ir.Op.Int32And, helios_ir.Rep.Int32, [aux_w, k_asc][..])
    k_zero := try g.AddImm(inb_blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    is_asc := try g.Add(inb_blk, helios_ir.Op.Int32Ne, helios_ir.Rep.Bit, [asc_bits, k_zero][..])

    ascii_blk := try g.AddBlock()
    _ = try g.SetBranch(inb_blk, is_asc, ascii_blk, slow_blk)

    var use_idx := idx_i
    if b.SpectreMask() {
        len_w64 := try g.Add(ascii_blk, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, [len_u][..])
        use_idx = try LowEmitCapMaskHere(g, ascii_blk, idx_i, len_w64)
    }
    cu := try g.Add(ascii_blk, helios_ir.Op.StringCodeUnit, helios_ir.Rep.Int32, [s_idx, use_idx][..])
    try g.SetLocs(cu, helios_ir.LocSet.Empty())
    boxed := try g.Add(ascii_blk, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [cu][..])
    try LowAddPred(st, ascii_blk, boxed)

    b.SetBlock(slow_blk)
    st.args.Clear()
    st.args.Push(callee) else { fail LowOom() }
    st.args.Push(this_n) else { fail LowOom() }
    st.args.Push(idx_v) else { fail LowOom() }
    flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript
    slow_res := try b.Call(g, helios_ir.Op.CallJs, 0, st.args.Items(), flags, dest)
    try LowAddPred(st, b.Block(), slow_res)

    try LowJoin(st, b, g)
    return true
}

// `Call d, fn, this, args, f` (`has_this == true`) and `CallUndefThis d, fn, args, f` (`has_this == false`):
// 1. Bound host `fast_ok` call (`LowHostCall` / `CallFast` with `LowHostEntryBit`, 06 B1/B3);
// 2. Direct `%RegExp.prototype%.{exec,test}` 1-arg method call (`LowHostRegExpDirect`, `W2C`);
// 3. Monomorphic non-inlined JS fast entry (`JsFastTarget` -> `CheckFunction` + `CheckSameRealm` + `CallFast`, 12 5.6);
// 4. Direct `Op.CallJs` with `callee`, `this` (or `undefined`), and exact argument run (CT2 route 1).
LowEmitCallOp[S: LowSource, V: ValidityCells](st: mut LowState, src: &S, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr, has_this: bool): layout.CompileError!bool {
    if has_this && try LowHostCall(st, src, b, g, ins) {
        return true
    }
    want_ops := if has_this { 5 } else { 4 }
    if int(ins.operand_count) != want_ops {
        return false
    }
    dest := Trunc[u32](ins.operands[0].val)
    callee := try b.Reg(int(ins.operands[1].val))
    this_n := if has_this {
        try b.Reg(int(ins.operands[2].val))
    } else {
        try LowWord(g, b.Block(), word.Undefined)
    }
    run := ins.operands[if has_this { 3 } else { 2 }]
    slot := Trunc[u32](ins.operands[if has_this { 4 } else { 3 }].val)
    prof := b.input.Profile(slot)

    // Inline 1-arg `%String.prototype%.charCodeAt(i)` (`W4B`): lowers directly to `Op.StringCodeUnit` on ASCII
    // strings with zero-deopt OOB `NaN` and exact `CallJs` fallback for non-ASCII / non-String / non-Int32.
    if has_this && run.count == 1 && !b.SiteHolds(helios_ir.CheckKind.Function) {
        cc_meta := LowStringCharCodeAtMeta()
        if cc_meta.valid && LowCalleeFromStringProtoSlot(&*g, callee, cc_meta.byte_off) {
            idx_v := try b.Reg(int(run.val))
            return try LowEmitStringCharCodeAtCall(st, b, g, cells, callee, this_n, idx_v, dest, cc_meta.fn_index)
        }
    }

    // Direct 1-arg `%RegExp.prototype%.{exec,test}` fast host call (`W2C`): skips `VmStack` native-frame push,
    // `EnterNative`, and `AdapterCallNative` when `callee` is unmodified intrinsic `exec`/`test`, falling back
    // cleanly to `runtime.Call` on any mismatch or nursery full.
    if has_this && run.count == 1 && LowCalleeFromRegExpProto(&*g, callee) {
        st.args.Clear()
        st.args.Push(callee) else { fail LowOom() }
        st.args.Push(this_n) else { fail LowOom() }
        st.args.Push(try b.Reg(int(run.val))) else { fail LowOom() }
        flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript
        c := try b.Call(g, helios_ir.Op.CallFast, LowHostEntryBit | u64(LowHostRegExpDirect), st.args.Items(), flags, dest)
        try b.SetReg(int(dest), c)
        return true
    }

    // Bound host functions (`06 B1/B3`) and direct WebAssembly Exported Function calls (`W1L`):
    // - `LowHostWasmDirect`: lowers `0..4`-arg `Call` / `CallUndefThis` directly to `CallFast(LowHostWasmDirect)`
    //   without speculative `CheckFunction` guards (polymorphic JS callees fall back cleanly with zero deopts);
    //   arity > 4 falls through to general `Op.CallJs`.
    // - Other bound host entries emit fast `CallFast` when qualifying or return `false` (`CallGeneric`).
    if prof.ntargets == 1 {
        if h := src.HostFast(prof.targets[0]) {
            if h.entry == LowHostWasmDirect {
                if run.count <= 4 {
                    st.args.Clear()
                    st.args.Push(callee) else { fail LowOom() }
                    st.args.Push(this_n) else { fail LowOom() }
                    for r in int(run.val)..int(run.val) + int(run.count) {
                        st.args.Push(try b.Reg(r)) else { fail LowOom() }
                    }
                    flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript
                    c := try b.Call(g, helios_ir.Op.CallFast, LowHostEntryBit | u64(LowHostWasmDirect), st.args.Items(), flags, dest)
                    try b.SetReg(int(dest), c)
                    return true
                }
            } else {
                if !has_this && h.values && run.count == u32(h.arity) &&
                    (h.flags & (helios_ir.CallMayCollect | helios_ir.CallMayRunScript)) == 0 &&
                    !b.SiteHolds(helios_ir.CheckKind.Function) && !b.SiteHolds(helios_ir.CheckKind.SameRealm) {
                    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Function, helios_ir.Op.CheckFunction, callee, u64(prof.targets[0]))
                    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.SameRealm, helios_ir.Op.CheckSameRealm, callee, 0)
                    st.args.Clear()
                    st.args.Push(callee) else { fail LowOom() }
                    st.args.Push(this_n) else { fail LowOom() }
                    for r in int(run.val)..int(run.val) + int(run.count) {
                        st.args.Push(try b.Reg(r)) else { fail LowOom() }
                    }
                    c := try b.Call(g, helios_ir.Op.CallFast, LowHostEntryBit | u64(h.entry), st.args.Items(), h.flags, dest)
                    try b.SetReg(int(dest), c)
                    return true
                }
                return false
            }
        }
    }

    // Monomorphic JS fast entry (`CallFast`) when the callee has a compiled fast entry matching `argc`.
    if prof.ntargets == 1 && !b.SiteHolds(helios_ir.CheckKind.Function) && !b.SiteHolds(helios_ir.CheckKind.SameRealm) {
        if jf := src.JsFastTarget(prof.targets[0]) {
            if run.count == u32(jf.arity) {
                try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Function, helios_ir.Op.CheckFunction, callee, u64(prof.targets[0]))
                try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.SameRealm, helios_ir.Op.CheckSameRealm, callee, 0)
                st.args.Clear()
                st.args.Push(callee) else { fail LowOom() }
                st.args.Push(this_n) else { fail LowOom() }
                for r in int(run.val)..int(run.val) + int(run.count) {
                    st.args.Push(try b.Reg(r)) else { fail LowOom() }
                }
                flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript
                c := try b.Call(g, helios_ir.Op.CallFast, u64(jf.code_index), st.args.Items(), flags, dest)
                try b.SetReg(int(dest), c)
                return true
            }
        }
    }

    // General JS call (`Op.CallJs`, CT2 route 1).
    st.args.Clear()
    st.args.Push(callee) else { fail LowOom() }
    st.args.Push(this_n) else { fail LowOom() }
    for r in int(run.val)..int(run.val) + int(run.count) {
        st.args.Push(try b.Reg(r)) else { fail LowOom() }
    }
    flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript
    c := try b.Call(g, helios_ir.Op.CallJs, 0, st.args.Items(), flags, dest)
    try b.SetReg(int(dest), c)
    return true
}

// `New d, fn, nt, args, f`: lowers directly to `Op.ConstructJs` with `callee`, `new_target`, and argument run.
LowEmitNewOp(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.operand_count != 5 {
        return false
    }
    dest := Trunc[u32](ins.operands[0].val)
    callee := try b.Reg(int(ins.operands[1].val))
    nt := try b.Reg(int(ins.operands[2].val))
    run := ins.operands[3]
    st.args.Clear()
    st.args.Push(callee) else { fail LowOom() }
    st.args.Push(nt) else { fail LowOom() }
    for r in int(run.val)..int(run.val) + int(run.count) {
        st.args.Push(try b.Reg(r)) else { fail LowOom() }
    }
    flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript
    c := try b.Call(g, helios_ir.Op.ConstructJs, 0, st.args.Items(), flags, dest)
    try b.SetReg(int(dest), c)
    return true
}

// `NewObject d, k, f`: lowers ordinary empty/boilerplate objects with a validated `ShapeSpace` shape id to
// `Op.AllocObject` + `BoxIndex(Object)`, unlocking O2 Partial Escape Analysis + Scalar Replacement (`6.7`).
LowEmitNewObject[S: LowSource](src: &S, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.operand_count != 3 || ins.operands[1].val < 0 {
        return false
    }
    ent := b.Record().consts.Get(Trunc[u32](ins.operands[1].val)) else { return false }
    if ent.tag != lumen.ConstTag.ObjectBlueprint || ent.u32_b != 0 || ent.blob_len != 0 {
        return false
    }
    var bp_shape := ent.u32_a
    if bp_shape == 0 {
        site := src.RayPropSite(b.FnIndex(), b.Pc(), 0) else { return false }
        if site.count != 1 || site.entries[0].shape_id == 0 {
            return false
        }
        bp_shape = site.entries[0].shape_id
    }
    sh := src.ObjectBoilerplateShape(bp_shape) else { return false }
    blk := b.Block()
    obj := try g.AddImm(blk, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, u64(sh), helios_ir.NoInputs)
    boxed := try g.AddImm(blk, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [obj][..])
    try b.SetReg(int(ins.operands[0].val), boxed)
    return true
}

// `NewArray d, k, f`: lowers empty/fixed-length array blueprints with no constant payload to `Op.AllocArray` + `BoxIndex`.
LowEmitNewArray(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.operand_count != 3 || ins.operands[1].val < 0 {
        return false
    }
    ent := b.Record().consts.Get(Trunc[u32](ins.operands[1].val)) else { return false }
    if ent.tag != lumen.ConstTag.ArrayBlueprint || ent.blob_len != 0 || ent.u32_a > u32(elements.KindHoleyAny) || ent.u32_b > 1024 {
        return false
    }
    blk := b.Block()
    len_n := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(ent.u32_b), helios_ir.NoInputs)
    arr := try g.AddImm(blk, helios_ir.Op.AllocArray, helios_ir.Rep.Index32, u64(ent.u32_a), [len_n][..])
    boxed := try g.AddImm(blk, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [arr][..])
    try b.SetReg(int(ins.operands[0].val), boxed)
    return true
}

// `NewArrayFromRun d, elems, f`: lowers small array literals (`<= 16` elements) to specialized `Op.AllocArray`
// (`KindPackedRef32` for all-Object runs, `KindPackedInt32` for all-Int32 runs, else `KindPackedAny`; `W3A`)
// plus `Op.StoreElement` writes (masked for J35 / L8-06 Spectre compliance; `[B-8]` hoists all eager
// `CheckBounds` guards strictly BEFORE `Op.AllocArray` so `J24` / `CheckBuildEager` holds).
LowEmitNewArrayFromRun[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.operand_count != 3 {
        return false
    }
    run := ins.operands[1]
    if run.count > 16 {
        return false
    }
    if run.count > 0 && b.SpectreMask() && b.SiteHolds(helios_ir.CheckKind.Bounds) {
        return false
    }
    // Classify run elements BEFORE emitting any IR so we pick the tightest packed element kind safely (`W3A`).
    var elem_kind := elements.KindPackedAny
    var raw_vals: [16]helios_ir.NodeId = [helios_ir.NoNode; 16]
    var unbox_vals: [16]helios_ir.NodeId = [helios_ir.NoNode; 16]
    var i32_consts: [16]u32 = [0; 16]
    var is_i32_const: [16]bool = [false; 16]
    if run.count > 0 {
        var all_ref32 := true
        var all_int32 := true
        for i in 0..int(run.count) {
            v := try b.Reg(int(run.val) + i)
            raw_vals[i] = v
            if v == helios_ir.NoNode || int(v) >= g.NodeCount() || g.IsDead(v) {
                all_ref32 = false
                all_int32 = false
                continue
            }
            vop := g.Op(v)
            if vop == helios_ir.Op.BoxIndex && g.InputCount(v) == 1 &&
                g.NodeAt(v).imm == u64(u8(helios_ir.TagKind.Object)) {
                inner := g.Input(v, 0)
                if inner != helios_ir.NoNode && int(inner) < g.NodeCount() && !g.IsDead(inner) &&
                    g.RepOf(inner) == helios_ir.Rep.Index32 {
                    unbox_vals[i] = inner
                } else {
                    all_ref32 = false
                }
                all_int32 = false
            } else if vop == helios_ir.Op.BoxInt32 && g.InputCount(v) == 1 {
                inner := g.Input(v, 0)
                if inner != helios_ir.NoNode && int(inner) < g.NodeCount() && !g.IsDead(inner) &&
                    g.RepOf(inner) == helios_ir.Rep.Int32 {
                    unbox_vals[i] = inner
                } else {
                    all_int32 = false
                }
                all_ref32 = false
            } else if vop == helios_ir.Op.ConstTagged && word.IsInt32(g.NodeAt(v).imm) {
                is_i32_const[i] = true
                i32_consts[i] = Trunc[u32](g.NodeAt(v).imm)
                all_ref32 = false
            } else {
                all_ref32 = false
                all_int32 = false
            }
        }
        if all_ref32 {
            elem_kind = elements.KindPackedRef32
        } else if all_int32 {
            elem_kind = elements.KindPackedInt32
        }
    }
    var idxs: [16]helios_ir.NodeId = [helios_ir.NoNode; 16]
    if run.count > 0 && b.SpectreMask() {
        len_u := try g.AddImm(b.Block(), helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, u64(run.count), helios_ir.NoInputs)
        for i in 0..int(run.count) {
            idxs[i] = try g.AddImm(b.Block(), helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, Trunc[u64](i), helios_ir.NoInputs)
            try LowEmitCheck2(b, g, cells, helios_ir.CheckKind.Bounds, helios_ir.Op.CheckBounds, idxs[i], len_u)
        }
    }
    blk := b.Block()
    len_n := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(run.count), helios_ir.NoInputs)
    arr := try g.AddImm(blk, helios_ir.Op.AllocArray, helios_ir.Rep.Index32, u64(elem_kind), [len_n][..])
    if run.count > 0 {
        elems := try LowLoadField(g, blk, arr, cage.OffElements, helios_ir.Rep.Index32)
        len_w := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, u64(run.count), helios_ir.NoInputs)
        locs := helios_ir.LocSet.Elements(elem_kind)
        needs_barrier := elem_kind != elements.KindPackedInt32
        for i in 0..int(run.count) {
            store_v := if elem_kind == elements.KindPackedRef32 {
                unbox_vals[i]
            } else if elem_kind == elements.KindPackedInt32 {
                if is_i32_const[i] {
                    try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(i32_consts[i]), helios_ir.NoInputs)
                } else {
                    unbox_vals[i]
                }
            } else {
                raw_vals[i]
            }
            masked := if b.SpectreMask() {
                try LowEmitConstMaskHere(g, blk, idxs[i], run.count)
            } else {
                idx_i := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, Trunc[u64](i), helios_ir.NoInputs)
                try LowMaskElemIdx(&*b, g, blk, idx_i, len_w)
            }
            st_n := try g.AddImm(blk, helios_ir.Op.StoreElement, helios_ir.Rep.None, u64(elem_kind), [elems, masked, store_v][..])
            try g.SetLocs(st_n, locs)
            if needs_barrier {
                try g.SetFlags(st_n, helios_ir.StoreBarrier)
            }
        }
    }
    boxed := try g.AddImm(blk, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [arr][..])
    try b.SetReg(int(ins.operands[0].val), boxed)
    return true
}

// ---- Closures, Capture Cells, Local Cells & TDZ ----

// Emits a branch-to-eager-exit TDZ hole guard (`TagTest(Hole)` -> `Exit(NotHole, eager)` on hole, else continue),
// avoiding `CallGeneric` so checked cell ops work inside inlined frames as well (`CL3`, `J24`).
LowEmitHoleGuard(b: mut Builder, g: mut helios_ir.Graph, val: helios_ir.NodeId): layout.CompileError!void {
    blk := b.Block()
    is_hole := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Hole)), [val][..])
    hole_blk := try g.AddBlock()
    ok_blk := try g.AddBlock()
    _ = try g.SetBranch(blk, is_hole, hole_blk, ok_blk)
    fs := try b.EagerState(g)
    _ = try g.SetExit(hole_blk, helios_ir.CheckKind.NotHole, fs)
    b.SetBlock(ok_blk)
}

// `LdNewTarget d`: reads the frame's `new_target` header node (`ParamNewTarget` or inlined `undefined`).
LowEmitLdNewTarget(b: mut Builder, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.operand_count != 1 || b.new_target == helios_ir.NoNode {
        return false
    }
    try b.SetReg(int(ins.operands[0].val), b.new_target)
    return true
}

// `NewCell d, s`: allocates a heap capture cell initialized with `s` (`Op.AllocCell` + `BoxIndex(Object)`).
LowEmitNewCell(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.operand_count != 2 {
        return false
    }
    init_v := try b.Reg(int(ins.operands[1].val))
    blk := b.Block()
    cell := try g.Add(blk, helios_ir.Op.AllocCell, helios_ir.Rep.Index32, [init_v][..])
    boxed := try g.AddImm(blk, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [cell][..])
    try b.SetReg(int(ins.operands[0].val), boxed)
    return true
}

// `LdLocalCell d, c` and `LdLocalCellChecked d, c`: reads `layout.CaptureCellValue` from local cell register `c`.
LowEmitLdLocalCell(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, checked: bool): layout.CompileError!bool {
    if ins.operand_count != 2 {
        return false
    }
    cell_w := try b.Reg(int(ins.operands[1].val))
    blk := b.Block()
    cell_idx := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [cell_w][..])
    val := try LowLoadField(g, blk, cell_idx, u64(layout.CaptureCellValue), helios_ir.Rep.Tagged)
    if checked {
        try LowEmitHoleGuard(b, g, val)
    }
    try b.SetReg(int(ins.operands[0].val), val)
    return true
}

// `StLocalCell c, v` and `StLocalCellChecked c, v`: writes `layout.CaptureCellValue` with `StoreBarrier` (TDZ-checked before write when `checked`).
LowEmitStLocalCell(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, checked: bool): layout.CompileError!bool {
    if ins.operand_count != 2 {
        return false
    }
    cell_w := try b.Reg(int(ins.operands[0].val))
    val := try b.Reg(int(ins.operands[1].val))
    blk := b.Block()
    cell_idx := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [cell_w][..])
    if checked {
        cur := try LowLoadField(g, blk, cell_idx, u64(layout.CaptureCellValue), helios_ir.Rep.Tagged)
        try LowEmitHoleGuard(b, g, cur)
    }
    sblk := b.Block()
    n := try g.AddImm(sblk, helios_ir.Op.StoreField, helios_ir.Rep.None, u64(layout.CaptureCellValue), [cell_idx, val][..])
    try g.SetLocs(n, helios_ir.LocSet.Field(0, Trunc[u32](layout.CaptureCellValue)))
    try g.SetFlags(n, helios_ir.StoreBarrier)
    return true
}

// `CheckTdz s, k`: guards that register `s` is not the TDZ hole sentinel.
LowEmitCheckTdz(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.operand_count != 2 {
        return false
    }
    val := try b.Reg(int(ins.operands[0].val))
    try LowEmitHoleGuard(b, g, val)
    return true
}

// `LdCapture d, n`: reads immutable by-value capture slot `n` directly from `b.callee` (`closure.CaptureOffset`).
LowEmitLdCapture(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.operand_count != 2 || b.callee == helios_ir.NoNode || ins.operands[1].val < 0 {
        return false
    }
    cap_idx := Trunc[u32](ins.operands[1].val)
    off := closure.CaptureOffset(cap_idx)
    blk := b.Block()
    cls_idx := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [b.callee][..])
    val := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, off, [cls_idx][..])
    // Value capture slots are written once at CreateClosure and immutable thereafter.
    try g.SetLocs(val, helios_ir.LocSet.Empty())
    try b.SetReg(int(ins.operands[0].val), val)
    return true
}

// `LdCell d, n` and `LdCellChecked d, n`: loads capture cell reference from `b.callee`, then reads `CaptureCellValue`.
LowEmitLdCell(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, checked: bool): layout.CompileError!bool {
    if ins.operand_count != 2 || b.callee == helios_ir.NoNode || ins.operands[1].val < 0 {
        return false
    }
    cap_idx := Trunc[u32](ins.operands[1].val)
    off := closure.CaptureOffset(cap_idx)
    blk := b.Block()
    cls_idx := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [b.callee][..])
    cell_w := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, off, [cls_idx][..])
    try g.SetLocs(cell_w, helios_ir.LocSet.Empty())
    cell_idx := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [cell_w][..])
    val := try LowLoadField(g, blk, cell_idx, u64(layout.CaptureCellValue), helios_ir.Rep.Tagged)
    if checked {
        try LowEmitHoleGuard(b, g, val)
    }
    try b.SetReg(int(ins.operands[0].val), val)
    return true
}

// `StCell n, v` and `StCellChecked n, v`: loads capture cell reference from `b.callee`, TDZ-checks if `checked`, and
// writes `CaptureCellValue` with `StoreBarrier`.
LowEmitStCell(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, checked: bool): layout.CompileError!bool {
    if ins.operand_count != 2 || b.callee == helios_ir.NoNode || ins.operands[0].val < 0 {
        return false
    }
    cap_idx := Trunc[u32](ins.operands[0].val)
    off := closure.CaptureOffset(cap_idx)
    val := try b.Reg(int(ins.operands[1].val))
    blk := b.Block()
    cls_idx := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [b.callee][..])
    cell_w := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, off, [cls_idx][..])
    try g.SetLocs(cell_w, helios_ir.LocSet.Empty())
    cell_idx := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [cell_w][..])
    if checked {
        cur := try LowLoadField(g, blk, cell_idx, u64(layout.CaptureCellValue), helios_ir.Rep.Tagged)
        try LowEmitHoleGuard(b, g, cur)
    }
    sblk := b.Block()
    n := try g.AddImm(sblk, helios_ir.Op.StoreField, helios_ir.Rep.None, u64(layout.CaptureCellValue), [cell_idx, val][..])
    try g.SetLocs(n, helios_ir.LocSet.Field(0, Trunc[u32](layout.CaptureCellValue)))
    try g.SetFlags(n, helios_ir.StoreBarrier)
    return true
}
