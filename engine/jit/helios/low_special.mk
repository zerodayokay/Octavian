// Why: Hot Spectrum opcodes whose semantic tables are stubs (constants, globals, calls, allocations, closures, cells, and TDZ checks) need direct Helios IR lowering.
// What: LowIsJ5Primitive, LowSpecialOp, LowEmitLdHole, LowEmitLdConst, LowGlobalKeyAtom, LowEmitGetGlobal, LowGlobalKindGuard, LowEmitSetGlobal, LowEmitCallOp, LowEmitNewOp, LowEmitNewObject, LowEmitNewArray, LowEmitNewArrayFromRun, LowEmitHoleGuard, LowEmitLdNewTarget, LowEmitNewCell, LowEmitLdLocalCell, LowEmitStLocalCell, LowEmitCheckTdz, LowEmitLdCapture, LowEmitLdCell, and LowEmitStCell.
// How: Dispatches special opcodes before generic table lowering, folding primitive constants/globals guarded by VC7 cells, hoisting eager bounds checks before allocations, and applying Spectre index masks on literal element stores.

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
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.cage
import oct_heap.word
import oct_object.closure
import oct_object.elements
import oct_object.protector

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
        ops.Op.StrictEq { try LowEmitStrictEqConst(b, g, ins, false) }
        ops.Op.StrictNe { try LowEmitStrictEqConst(b, g, ins, true) }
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

// True when `n` is a `ConstTagged` of a JS special primitive (`Undefined`, `Null`, `True`, `False`) whose
// `IsStrictlyEqual` (ECMA-262 7.2.15) is exact 64-bit `TaggedEq` against any JS value word (no NaN, no HTMLDDA).
LowIsStrictEqSpecialConst(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || g.IsDead(n) {
        return false
    }
    if g.Op(n) != helios_ir.Op.ConstTagged {
        return false
    }
    w := g.NodeAt(n).imm
    return w == word.Undefined || w == word.Null || w == word.True || w == word.False
}

// Lowers `StrictEq` / `StrictNe` when either operand is a static special primitive (`null`, `undefined`, `true`, `false`)
// directly to `TaggedEq` (+ `BitNot` for `StrictNe`) + `BoxBit` with zero guards and zero deopts (`O12B`).
LowEmitStrictEqConst(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, invert: bool): layout.CompileError!bool {
    if ins.operand_count != 4 {
        return false
    }
    a := try b.Reg(int(ins.operands[1].val))
    rhs := try b.Reg(int(ins.operands[2].val))
    if !LowIsStrictEqSpecialConst(&*g, a) && !LowIsStrictEqSpecialConst(&*g, rhs) {
        return false
    }
    blk := b.Block()
    var bit := try g.Add(blk, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [a, rhs][..])
    if invert {
        bit = try g.Add(blk, helios_ir.Op.BitNot, helios_ir.Rep.Bit, [bit][..])
    }
    boxed := try g.Add(blk, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [bit][..])
    try b.SetReg(int(ins.operands[0].val), boxed)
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
    if info.state == protector.GlobalCellState.Constant && has_valid_dep && LowIsJ5Primitive(info.const_val) {
        try b.AddDep(Assumption(cluster: false, cell: info.validity_cell))
        val = try LowWord(g, blk, info.const_val)
    } else if !info.is_scope && (info.non_configurable || has_valid_dep) {
        if has_valid_dep {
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

// Maps a `GlobalValueKind` to its required `helios_ir.TagKind` and `CheckKind` for `ConstantType` `SetGlobal` (``).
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

// `SetGlobal k, v, f` (`EX8`/`VC7`, ``): emits `Op.StoreGlobal(slot)` (`StoreBarrier`, `LocSet.Globals`) ONLY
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

// `Call d, fn, this, args, f` (`has_this == true`) and `CallUndefThis d, fn, args, f` (`has_this == false`):
// 1. Bound host `fast_ok` call (`LowHostCall` / `CallFast` with `LowHostEntryBit`, 06 B1/B3);
// 2. Monomorphic non-inlined JS fast entry (`JsFastTarget` -> `CheckFunction` + `CheckSameRealm` + `CallFast`, 12 5.6);
// 3. Direct `Op.CallJs` with `callee`, `this` (or `undefined`), and exact argument run (CT2 route 1).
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

    // Bound host functions (`06 B1/B3`): if the target is a bound host entry, either emit its fast `CallFast`
    // (handled above for `Call` and below for `CallUndefThis`) or return `false` so non-qualifying host entries
    // (wrong arity, unboxed scalar ABI, may-collect/may-run-script, or held ledger) stay `CallGeneric`.
    if prof.ntargets == 1 {
        if h := src.HostFast(prof.targets[0]) {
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

// `NewArrayFromRun d, elems, f`: lowers small array literals (`<= 16` elements) to `Op.AllocArray(KindPackedAny)`
// plus barriered `Op.StoreElement` writes (masked for J35 / Spectre compliance; `` hoists all eager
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
    arr := try g.AddImm(blk, helios_ir.Op.AllocArray, helios_ir.Rep.Index32, u64(elements.KindPackedAny), [len_n][..])
    if run.count > 0 {
        elems := try LowLoadField(g, blk, arr, cage.OffElements, helios_ir.Rep.Index32)
        len_w := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, u64(run.count), helios_ir.NoInputs)
        locs := helios_ir.LocSet.Elements(elements.KindPackedAny)
        for i in 0..int(run.count) {
            v := try b.Reg(int(run.val) + i)
            masked := if b.SpectreMask() {
                try LowEmitConstMaskHere(g, blk, idxs[i], run.count)
            } else {
                idx_i := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, Trunc[u64](i), helios_ir.NoInputs)
                try LowMaskElemIdx(&*b, g, blk, idx_i, len_w)
            }
            st_n := try g.AddImm(blk, helios_ir.Op.StoreElement, helios_ir.Rep.None, u64(elements.KindPackedAny), [elems, masked, v][..])
            try g.SetLocs(st_n, locs)
            try g.SetFlags(st_n, helios_ir.StoreBarrier)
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
