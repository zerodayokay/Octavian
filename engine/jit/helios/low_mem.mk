// Live RayIcCache property, keyed-element, TypedArray, SharedStruct/SharedArray, and BrandSlot lowering
// (, `12 5.7`, `04 5.1 A12/A13`, `04 14.7 A36`, `06 B11`, `07 12.2 L8-06`).

import helios_ir
import layout
import oct_exec.builtins.buffer
import oct_exec.builtins.typedarray
import oct_exec.ic
import oct_front.lumen
import oct_front.spectrum.defs.builtins
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.protector

const LowPolyPairsCap: int = ic.RayIcPolyMax * 2

// Helper: unwraps `BoxIndex(Object, inner)` directly when `recv_val` is already a boxed Object cage index
// (e.g. straight from `LoadElement(KindPackedRef32)`), avoiding redundant `CheckTag(Object)` + `UnboxIndex`
// on the critical dependency chain of `LoadPropPoly` / `LoadPropMega` / `CheckShape` .
LowUnwrapObjIndex[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, recv_val: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    if recv_val != helios_ir.NoNode && int(recv_val) < g.NodeCount() && !g.IsDead(recv_val) &&
        g.Op(recv_val) == helios_ir.Op.BoxIndex && g.InputCount(recv_val) == 1 &&
        g.NodeAt(recv_val).imm == u64(u8(helios_ir.TagKind.Object)) {
        inner := g.Input(recv_val, 0)
        if inner != helios_ir.NoNode && int(inner) < g.NodeCount() && !g.IsDead(inner) &&
            g.RepOf(inner) == helios_ir.Rep.Index32 {
            return inner
        }
    }
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, recv_val, u64(u8(helios_ir.TagKind.Object)))
    return try g.Add(b.Block(), helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [recv_val][..])
}

// Helper: emits a single-input `Check` node via `Builder.Speculate` (caller verified `!b.SiteHolds(kind)`).
LowEmitCheck1[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, kind: helios_ir.CheckKind, op: helios_ir.Op, v: helios_ir.NodeId, imm: u64): layout.CompileError!void {
    s := SpecGuard(kind, op, v, imm)
    r := try b.Speculate(g, cells, &s)
    if r.outcome == SpecOutcome.Generic {
        fail LowBad()
    }
}

// Helper: emits a two-input `Check` node (e.g. `CheckBounds`) via `Builder.Speculate`.
LowEmitCheck2[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, kind: helios_ir.CheckKind, op: helios_ir.Op, a: helios_ir.NodeId, bnd: helios_ir.NodeId): layout.CompileError!void {
    s := Speculation(kind: kind, op: op, ins: [a, bnd], nins: 2, imm: 0, cell: Assumption(cluster: false, cell: BuildNoCell))
    r := try b.Speculate(g, cells, &s)
    if r.outcome == SpecOutcome.Generic {
        fail LowBad()
    }
}

// True when node `v` is statically known to hold an A13-shareable JS primitive (`Number | Boolean | Undefined | Null`).
LowIsStaticPrimitive(g: &helios_ir.Graph, v: helios_ir.NodeId): bool {
    if v == helios_ir.NoNode || int(v) >= g.NodeCount() || g.IsDead(v) {
        return false
    }
    return match g.Op(v) {
        .BoxInt32 | .BoxUint32 | .BoxFloat64 | .BoxBit { true }
        .ConstTagged {
            w := g.NodeAt(v).imm
            word.IsInt32(w) || word.IsValidBoxedDouble(w) || word.IsBoolean(w) || word.IsUndefined(w) || word.IsNull(w)
        }
        _ { false }
    }
}

// Emits the mandatory A13 value-shareability guard (`04 5.1`, ) before storing `val` into a `SharedStruct` or
// `SharedArray` slot. Accepts shareable primitives (`Number | Boolean | Undefined | Null`) inline; exits eagerly on
// references so Ray runs `04 3.2` publication and A13 validation.
LowEmitA13Guard[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, val: helios_ir.NodeId): layout.CompileError!void {
    if LowIsStaticPrimitive(&*g, val) {
        return
    }
    blk := b.Block()
    t_num := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Number)), [val][..])
    t_bool := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Boolean)), [val][..])
    t_null := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Nullish)), [val][..])
    or1 := try g.Add(blk, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [t_num, t_bool][..])
    ok := try g.Add(blk, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [or1, t_null][..])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, ok, 0)
}

// Appends a dynamic-capacity Spectre index mask (`Select(cap <= 1, 0, smear6(cap - 1)) & idx`) to `blk`, matching
// `HeliosEmitSpectreCapMask` and `HeliosCheckSpectreMaskWithProofs` (`07 12.2`, `L8-06`).
LowEmitCapMaskHere(g: mut helios_ir.Graph, blk: helios_ir.BlockId, idx: helios_ir.NodeId, cap_w64: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    zero := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
    one := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 1, helios_ir.NoInputs)
    cond := try g.Add(blk, helios_ir.Op.Word64Le, helios_ir.Rep.Bit, [cap_w64, one][..])
    var v := try g.Add(blk, helios_ir.Op.Word64Sub, helios_ir.Rep.Word64, [cap_w64, one][..])
    shifts: [6]u64 = [1, 2, 4, 8, 16, 32]
    for s in shifts {
        sc := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, s, helios_ir.NoInputs)
        sh := try g.Add(blk, helios_ir.Op.Word64Shr, helios_ir.Rep.Word64, [v, sc][..])
        v = try g.Add(blk, helios_ir.Op.Word64Or, helios_ir.Rep.Word64, [v, sh][..])
    }
    mask_w := try g.Add(blk, helios_ir.Op.Select, helios_ir.Rep.Word64, [cond, zero, v][..])
    if g.RepOf(idx) == helios_ir.Rep.Word64 {
        return try g.Add(blk, helios_ir.Op.Word64And, helios_ir.Rep.Word64, [idx, mask_w][..])
    }
    mask_i := try g.Add(blk, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [mask_w][..])
    return try g.Add(blk, helios_ir.Op.Int32And, helios_ir.Rep.Int32, [idx, mask_i][..])
}

// Appends a constant-capacity Spectre mask (`CageMask:W` or `Int32And:I32`) to `blk` (`07 12.2`, `L8-06`).
LowEmitConstMaskHere(g: mut helios_ir.Graph, blk: helios_ir.BlockId, idx: helios_ir.NodeId, cap: u32): layout.CompileError!helios_ir.NodeId {
    mask := u64(SpectreCapacityMask(cap))
    if g.RepOf(idx) == helios_ir.Rep.Word64 {
        return try g.AddImm(blk, helios_ir.Op.CageMask, helios_ir.Rep.Word64, mask, [idx][..])
    }
    k := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(Trunc[u32](mask)), helios_ir.NoInputs)
    return try g.Add(blk, helios_ir.Op.Int32And, helios_ir.Rep.Int32, [idx, k][..])
}

// Masks `idx_i32` (after `CheckBounds`) into `Int32` for `LoadElement`/`StoreElement`: Spectre dynamic cap mask when
// `b.SpectreMask` is enabled, else `IndexClamp` (J35).
LowMaskElemIdx(b: &Builder, g: mut helios_ir.Graph, blk: helios_ir.BlockId, idx_i32: helios_ir.NodeId, len_w64: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    if b.SpectreMask() {
        return try LowEmitCapMaskHere(g, blk, idx_i32, len_w64)
    }
    idx_u := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [idx_i32][..])
    idx_w := try g.Add(blk, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, [idx_u][..])
    clamped := try g.Add(blk, helios_ir.Op.IndexClamp, helios_ir.Rep.Word64, [idx_w, len_w64][..])
    return try g.Add(blk, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [clamped][..])
}

// Masks `idx_i32` (after `CheckBounds`) into `Word64` for `LoadTypedArray`/`StoreTypedArray`/`Atomic`: Spectre dynamic
// cap mask when `b.SpectreMask` is enabled, else `IndexClamp` (J35).
LowMaskWordIdx(b: &Builder, g: mut helios_ir.Graph, blk: helios_ir.BlockId, idx_i32: helios_ir.NodeId, len_w64: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    idx_u := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [idx_i32][..])
    idx_w := try g.Add(blk, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, [idx_u][..])
    if b.SpectreMask() {
        return try LowEmitCapMaskHere(g, blk, idx_w, len_w64)
    }
    return try g.Add(blk, helios_ir.Op.IndexClamp, helios_ir.Rep.Word64, [idx_w, len_w64][..])
}

// ---- BrandSlot & RayIcCache Property Lowering (`GetNamed`, `SetNamed`, `GetNamedOpt`) ----

// True when constant-pool entry `const_idx` is the 6-byte ASCII atom `"length"`.
LowIsLengthConst(b: &Builder, const_idx: i64): bool {
    if const_idx < 0 {
        return false
    }
    bs := b.Record().consts.AtomBytes(Trunc[u32](const_idx)) else { return false }
    return bs.Len() == 6 && bs[0] == 0x6C && bs[1] == 0x65 && bs[2] == 0x6E && bs[3] == 0x67 && bs[4] == 0x74 && bs[5] == 0x68
}

// True when constant-pool entry `const_idx` is the 10-byte ASCII atom `"charCodeAt"` .
LowIsCharCodeAtConst(b: &Builder, const_idx: i64): bool {
    if const_idx < 0 {
        return false
    }
    bs := b.Record().consts.AtomBytes(Trunc[u32](const_idx)) else { return false }
    return bs.Len() == 10 &&
        bs[0] == b'c' && bs[1] == b'h' && bs[2] == b'a' && bs[3] == b'r' &&
        bs[4] == b'C' && bs[5] == b'o' && bs[6] == b'd' && bs[7] == b'e' &&
        bs[8] == b'A' && bs[9] == b't'
}

// Lowers `GetNamed` of `"charCodeAt"` on a primitive String when Ray skips `PropIcSite` (`ray_env_props.mk:425`):
// emits `CheckTag(String)` + `LoadIntrinsic(StringProto)` + `CheckShape(sp_sids)` + `LoadField(cc_off)` ,
// feeding `LowEmitStringCharCodeAtCall` in `low_special.mk` for inline `Op.StringCodeUnit` lowering.
LowTryStringCharCodeAtGet[S: LowSource, V: ValidityCells](
    src: &S,
    b: mut Builder,
    g: mut helios_ir.Graph,
    cells: &V,
    ins: &lumen.DecodedInstr,
    key_atom: u32,
): layout.CompileError!bool {
    if ins.op != ops.Op.GetNamed || ins.operand_count != 4 || !LowIsCharCodeAtConst(&*b, ins.operands[2].val) {
        return false
    }
    if b.SiteHolds(helios_ir.CheckKind.String) || b.SiteHolds(helios_ir.CheckKind.Shape) {
        return false
    }
    sp := src.RayPropSite(b.FnIndex(), 0xFFFF_FFFE, key_atom) else { return false }
    cnt := Cast[int](sp.count)
    if cnt < 1 || cnt > ic.RayIcPolyMax || sp.entries[0].proto_intrinsic == 0 ||
        sp.entries[0].byte_off < Trunc[u32](layout.ObjectHeaderBytes) {
        return false
    }
    var sids: [ic.RayIcPolyMax]u32 = [0; ic.RayIcPolyMax]
    for i in 0..cnt {
        if sp.entries[i].shape_id == 0 {
            return false
        }
        sids[i] = sp.entries[i].shape_id
    }
    recv_val := try b.Reg(int(ins.operands[1].val))
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.String, helios_ir.Op.CheckTag, recv_val, u64(u8(helios_ir.TagKind.String)))
    blk := b.Block()
    intr_idx := u64(sp.entries[0].proto_intrinsic -% 1)
    proto_w := try g.AddImm(blk, helios_ir.Op.LoadIntrinsic, helios_ir.Rep.Tagged, intr_idx, helios_ir.NoInputs)
    try g.SetLocs(proto_w, helios_ir.LocSet.Empty())
    proto_idx := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [proto_w][..])
    psh_extra := try g.AddExtra(sids[0..cnt])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, proto_idx, psh_extra)
    res := try LowLoadField(g, b.Block(), proto_idx, u64(sp.entries[0].byte_off), helios_ir.Rep.Tagged)
    try b.SetReg(int(ins.operands[0].val), res)
    return true
}

// Lowers `GetNamed` of `"length"` on a known JS Array directly to `LoadField:T(obj, elements.OffArrayLength)`
// (`LocSet.Lengths`) when Ray skips `PropIcSite` for `InstanceArray.length` (`ray_env_props.mk:389`).
LowTryArrayLength[S: LowSource, V: ValidityCells](src: &S, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.op != ops.Op.GetNamed || ins.operand_count != 4 || !LowIsLengthConst(&*b, ins.operands[2].val) {
        return false
    }
    dest := Trunc[u32](ins.operands[0].val)
    recv_val := try b.Reg(int(ins.operands[1].val))
    // Fast path 1: receiver is a freshly constructed `BoxIndex(AllocArray)` -> zero guards required.
    if recv_val != helios_ir.NoNode && int(recv_val) < g.NodeCount() && !g.IsDead(recv_val) &&
        g.Op(recv_val) == helios_ir.Op.BoxIndex && g.InputCount(recv_val) == 1 {
        inner := g.Input(recv_val, 0)
        if inner != helios_ir.NoNode && int(inner) < g.NodeCount() && !g.IsDead(inner) && g.Op(inner) == helios_ir.Op.AllocArray {
            len_v := try g.AddImm(b.Block(), helios_ir.Op.LoadField, helios_ir.Rep.Tagged, elements.OffArrayLength, [inner][..])
            try g.SetLocs(len_v, helios_ir.LocSet.Lengths())
            try b.SetReg(int(dest), len_v)
            return true
        }
    }
    // Fast path 2: guard against up to 4 verified `InstanceArray` shapes observed in `fn_index`.
    if b.SiteHolds(helios_ir.CheckKind.Object) || b.SiteHolds(helios_ir.CheckKind.Shape) {
        return false
    }
    ks := src.RayKeyedSite(b.FnIndex(), 0xFFFF_FFFF) else { return false }
    if ks.megamorphic || ks.count == 0 {
        return false
    }
    kc := Cast[int](ks.count)
    klim := if kc < ic.RayIcPolyMax { kc } else { ic.RayIcPolyMax }
    var sids: [ic.RayIcPolyMax]u32 = [0; ic.RayIcPolyMax]
    var scount: int = 0
    for i in 0..klim {
        ke := ks.entries[i]
        if ke.is_array && ke.shape_id != 0 && src.ShapeKind(ke.shape_id) == LowShapeKind.Array && !src.Exotic(ke.shape_id) {
            sids[scount] = ke.shape_id
            scount += 1
        }
    }
    if scount == 0 {
        return false
    }
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, recv_val, u64(u8(helios_ir.TagKind.Object)))
    obj := try g.Add(b.Block(), helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [recv_val][..])
    sh_extra := try g.AddExtra(sids[0..scount])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, obj, sh_extra)
    len_v := try g.AddImm(b.Block(), helios_ir.Op.LoadField, helios_ir.Rep.Tagged, elements.OffArrayLength, [obj][..])
    try g.SetLocs(len_v, helios_ir.LocSet.Lengths())
    try b.SetReg(int(dest), len_v)
    return true
}

// True when two validated `PropIcEntry` arms perform the exact same memory access (e.g. pre-shrink and
// post-shrink slack-tracking shapes with identical inline/overflow/absent/proto slot layout), so a multi-shape
// guard can run one straight-line body with zero branch diamond.
LowPropArmsIdentical(a: &ic.PropIcEntry, b: &ic.PropIcEntry, is_func_a: bool, is_func_b: bool): bool {
    if is_func_a != is_func_b || a.kind != b.kind {
        return false
    }
    return match a.kind {
        ic.PropKindOwnInline | ic.PropKindSharedStruct { a.byte_off == b.byte_off && a.writable == b.writable }
        ic.PropKindOwnOverflow { a.overflow_idx == b.overflow_idx && a.writable == b.writable }
        ic.PropKindAbsent {
            a.chain_len == b.chain_len &&
                (a.chain_len == 0 || (a.proto_intrinsic == b.proto_intrinsic && a.proto_shapes[0] == b.proto_shapes[0]))
        }
        ic.PropKindProtoInline {
            a.byte_off == b.byte_off && a.holder_hops == b.holder_hops &&
                a.proto_intrinsic == b.proto_intrinsic && a.win_shape_id == b.win_shape_id &&
                a.proto_shapes[0] == b.proto_shapes[0] &&
                (a.holder_hops < 2 || a.proto_shapes[1] == b.proto_shapes[1])
        }
        ic.PropKindProtoOverflow {
            a.overflow_idx == b.overflow_idx && a.holder_hops == b.holder_hops &&
                a.proto_intrinsic == b.proto_intrinsic && a.win_shape_id == b.win_shape_id &&
                a.proto_shapes[0] == b.proto_shapes[0] &&
                (a.holder_hops < 2 || a.proto_shapes[1] == b.proto_shapes[1])
        }
        _ { false }
    }
}

// True when the current property/keyed IC bytecode's slot was marked unexecuted (`FbNone` with no IC chain).
LowSiteUnreached(b: &Builder, ins: &lumen.DecodedInstr): bool {
    if ins.operand_count < 4 || ins.operands[3].kind != sem.OperandKind.Slot || ins.operands[3].val < 0 {
        return false
    }
    prof := b.input.Profile(Trunc[u32](ins.operands[3].val))
    return prof.types == sem.FbNone && prof.ic_head == BuildNoStub
}

// Emits an eager `CheckKind.Unreached` exit for a property/keyed IC site that has never executed ,
// recording `(code, pc)` so `LiveShimExit` retires the stale code immediately and records `CheckKind.Unreached`
// in the cluster ledger (guaranteeing max 1 deopt). Advances `b` to a fresh 0-predecessor unreachable block so
// `BuildPass` completes the bytecode block cleanly and `BldRemoveUnreachable` prunes the dead tail.
LowEmitUnreachedExit(b: mut Builder, g: mut helios_ir.Graph, dest: u32): layout.CompileError!bool {
    blk := b.Block()
    if blk == helios_ir.NoBlock {
        return false
    }
    fs := try b.EagerState(g)
    x := try g.SetExit(blk, helios_ir.CheckKind.Unreached, fs)
    try g.SetSite(x, b.Frame().code, b.Pc())
    dead := try g.AddBlock()
    b.SetBlock(dead)
    if dest != helios_ir.NoReg {
        undef := try g.AddImm(dead, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
        try b.SetReg(int(dest), undef)
    }
    return true
}

// Lowers `GetNamed`, `SetNamed`, `DefineNamed`, or `GetNamedOpt` using live `BrandSlot` descriptors or
// `ic.RayIcCache` `PropIcSite` feedback . Returns true when handled.
LowRayProp[S: LowSource, V: ValidityCells](st: mut LowState, src: &S, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    is_get := ins.op == ops.Op.GetNamed || ins.op == ops.Op.GetNamedOpt
    is_opt := ins.op == ops.Op.GetNamedOpt
    is_set := ins.op == ops.Op.SetNamed
    is_define := ins.op == ops.Op.DefineNamed
    is_write := is_set || is_define
    if !is_get && !is_write {
        return false
    }
    if ins.operand_count != 4 {
        return false
    }
    dest := if is_get { Trunc[u32](ins.operands[0].val) } else { helios_ir.NoReg }
    // Check live BrandSlot inline accessor descriptor first (06 B11, : requires receiver shape + live VC4 dep).
    if !is_define {
        if ba := src.BrandAccessor(b.FnIndex(), b.Pc()) {
            if ba.is_store == is_set && !is_opt && ba.shape_id != 0 &&
                ba.validity_cell != BuildNoCell && ba.validity_cell != protector.InvalidCellId &&
                cells.Holds(Assumption(cluster: false, cell: ba.validity_cell)) &&
                !b.SiteHolds(helios_ir.CheckKind.Object) && !b.SiteHolds(helios_ir.CheckKind.Shape) &&
                !b.SiteHolds(helios_ir.CheckKind.BrandRange) {
                return try LowEmitBrandAccessor(b, g, cells, ins, ba, is_set)
            }
        }
    }
    key_atom := LowGlobalKeyAtom(&*b, ins.operands[if is_write { 1 } else { 2 }].val) else {
        if is_get && !is_opt {
            return try LowTryArrayLength(src, b, g, cells, ins)
        }
        return false
    }
    site := src.RayPropSite(b.FnIndex(), b.Pc(), key_atom) else {
        if is_get && !is_opt {
            if try LowTryArrayLength(src, b, g, cells, ins) {
                return true
            }
            if try LowTryStringCharCodeAtGet(src, b, g, cells, ins, key_atom) {
                return true
            }
        }
        if !is_define && LowSiteUnreached(&*b, ins) && !b.SiteHolds(helios_ir.CheckKind.Unreached) {
            return try LowEmitUnreachedExit(b, g, dest)
        }
        return false
    }
    if site.megamorphic {
        if is_opt || is_define {
            return false
        }
        // Two-tier megamorphic property lowering :
        // - Tier A (`GetNamed`, `!SiteHolds(Object) && !SiteHolds(IcMiss) && !SpectreMask`): `CheckTag(Object)` +
        // `UnboxIndex:Index32` + single-block `Op.LoadPropMega` (inline 2-way Fibonacci probe, zero tag check in
        // loop, keeps loop IVs in registers; exits on miss).
        // - Tier B (`SiteHolds(Object) || SiteHolds(IcMiss) || SpectreMask` or `SetNamed`): single-block
        // `CallStub(mega_imm)` (for `GetNamed`, `PipeEmitMegaGetStub` runs the inline probe first).
        if is_get && !b.SiteHolds(helios_ir.CheckKind.Object) && !b.SiteHolds(helios_ir.CheckKind.IcMiss) && !b.SpectreMask() {
            recv_val := try b.Reg(int(ins.operands[1].val))
            obj := try LowUnwrapObjIndex(b, g, cells, recv_val)
            s := SpecGuard(helios_ir.CheckKind.IcMiss, helios_ir.Op.LoadPropMega, obj, u64(key_atom))
            r := try b.Speculate(g, cells, &s)
            if r.outcome == SpecOutcome.Guarded {
                try g.SetLocs(r.node, helios_ir.LocSet.Unknown().WithoutGlobals())
                try b.SetReg(int(dest), r.node)
                return true
            }
        }
        kind := if is_set { ic.StubKindSet } else { ic.StubKindGet }
        strict_bit: u64 = if is_set && (b.Record().flags & lumen.FlagStrict) != 0 { 0x40 } else { 0 }
        mega_imm := ((u64(kind) | 0x80 | strict_bit) << 32) | u64(key_atom)
        st.preds.Clear()
        st.dest = dest
        try LowEmitGenericCall(st, b, g, ins, helios_ir.Op.CallStub, mega_imm)
        try LowJoin(st, b, g)
        return true
    }
    n := Cast[int](site.count)
    if n == 0 {
        if !is_define && !b.SiteHolds(helios_ir.CheckKind.Unreached) {
            return try LowEmitUnreachedExit(b, g, dest)
        }
        return false
    }
    if n < 1 || n > ic.RayIcPolyMax {
        return false
    }
    // Fast monomorphic String `.length` (`PropKindStringLength`): 1 x64 `StringLength` instruction!
    if is_get && n == 1 && site.entries[0].kind == ic.PropKindStringLength {
        if b.SiteHolds(helios_ir.CheckKind.String) {
            return false
        }
        recv_val := try b.Reg(int(ins.operands[1].val))
        if !is_opt {
            try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.String, helios_ir.Op.CheckTag, recv_val, u64(u8(helios_ir.TagKind.String)))
            blk := b.Block()
            s_idx := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [recv_val][..])
            slen := try g.Add(blk, helios_ir.Op.StringLength, helios_ir.Rep.Int32, [s_idx][..])
            try g.SetLocs(slen, helios_ir.LocSet.Empty())
            boxed := try g.Add(blk, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [slen][..])
            try b.SetReg(int(dest), boxed)
            return true
        }
        return false
    }
    // Direct user-prototype `GetNamed` / `GetNamedOpt` lowering : when any arm hits a non-intrinsic
    // user-prototype holder (`proto_intrinsic == 0 && win_byte_off > 0`), emit zero-deopt guarded `CallFast`
    // (`LowHostProtoBit | ic_slot`) carrying `(recv_val, key_atom)` instead of slow `CallGeneric`.
    if is_get {
        var user_proto_slot: u32 = 0
        var has_user_proto := false
        var all_get_arms := true
        for i in 0..n {
            ent := site.entries[i]
            if ent.shape_id == 0 || src.Exotic(ent.shape_id) {
                all_get_arms = false
                break
            }
            if (ent.kind == ic.PropKindProtoInline || ent.kind == ic.PropKindProtoOverflow) &&
                ent.proto_intrinsic == 0 && ent.win_byte_off > 0 && (ent.win_byte_off -% 1) <= LowHostProtoSlotMask {
                has_user_proto = true
                user_proto_slot = ent.win_byte_off -% 1
            } else if ent.kind != ic.PropKindOwnInline && ent.kind != ic.PropKindOwnOverflow &&
                ent.kind != ic.PropKindProtoInline && ent.kind != ic.PropKindProtoOverflow &&
                ent.kind != ic.PropKindAbsent {
                all_get_arms = false
                break
            }
        }
        if has_user_proto && all_get_arms {
            recv_val := try b.Reg(int(ins.operands[1].val))
            flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript
            imm := LowHostEntryBit | u64(LowHostProtoBit | user_proto_slot)
            if is_opt {
                st.preds.Clear()
                st.dest = dest
                blk := b.Block()
                is_null := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Nullish)), [recv_val][..])
                null_blk := try g.AddBlock()
                non_null_blk := try g.AddBlock()
                _ = try g.SetBranch(blk, is_null, null_blk, non_null_blk)
                undef := try LowWord(g, null_blk, word.Undefined)
                try LowAddPred(st, null_blk, undef)
                b.SetBlock(non_null_blk)
                k_atom := try LowWord(g, non_null_blk, word.BoxInt32(Trunc[i32](key_atom)))
                st.args.Clear()
                st.args.Push(recv_val) else { fail LowOom() }
                st.args.Push(k_atom) else { fail LowOom() }
                c := try b.Call(g, helios_ir.Op.CallFast, imm, st.args.Items(), flags, dest)
                try LowAddPred(st, b.Block(), c)
                try LowJoin(st, b, g)
                return true
            }
            k_atom := try LowWord(g, b.Block(), word.BoxInt32(Trunc[i32](key_atom)))
            st.args.Clear()
            st.args.Push(recv_val) else { fail LowOom() }
            st.args.Push(k_atom) else { fail LowOom() }
            c := try b.Call(g, helios_ir.Op.CallFast, imm, st.args.Items(), flags, dest)
            try b.SetReg(int(dest), c)
            return true
        }
    }
    // Validate every arm before emitting any node (PR4 exotic exclusion + AddInline VC2/VC3 + LazyPrototype + J23/J24).
    var has_shared_store := false
    var has_func_arm := false
    var has_absent_proto := false
    var add_vcs: [ic.RayIcPolyMax]u32 = [BuildNoCell; ic.RayIcPolyMax]
    for i in 0..n {
        ent := site.entries[i]
        if ent.shape_id == 0 || (ent.kind != ic.PropKindSharedStruct && src.Exotic(ent.shape_id)) {
            return false
        }
        if src.ShapeKind(ent.shape_id) == LowShapeKind.Function {
            has_func_arm = true
        }
        ok := match ent.kind {
            ic.PropKindOwnInline { !is_define && (!is_set || ent.writable) }
            ic.PropKindOwnOverflow { !is_define && (!is_set || ent.writable) }
            ic.PropKindProtoInline | ic.PropKindProtoOverflow {
                if !is_get || ent.proto_intrinsic == 0 || ent.proto_shapes[0] == 0 || src.Exotic(ent.proto_shapes[0]) {
                    false
                } else if ent.holder_hops == 1 {
                    has_absent_proto = true
                    true
                } else if ent.holder_hops == 2 && ent.win_shape_id > 0 && ent.proto_shapes[1] != 0 && !src.Exotic(ent.proto_shapes[1]) {
                    has_absent_proto = true
                    true
                } else {
                    false
                }
            }
            ic.PropKindAbsent {
                if !is_get {
                    false
                } else if ent.chain_len == 0 {
                    true
                } else if ent.chain_len == 1 && ent.proto_intrinsic > 0 && ent.proto_shapes[0] != 0 {
                    has_absent_proto = true
                    true
                } else {
                    false
                }
            }
            ic.PropKindDefineInline {
                is_define && ent.writable && ent.target_shape_id != 0 && !src.Exotic(ent.target_shape_id)
            }
            ic.PropKindSharedStruct {
                if is_define || src.ShapeKind(ent.shape_id) != LowShapeKind.SharedStruct {
                    false
                } else if is_set {
                    if !ent.writable {
                        false
                    } else {
                        has_shared_store = true
                        true
                    }
                } else {
                    true
                }
            }
            ic.PropKindAddInline {
                if !is_set || !ent.writable || ent.target_shape_id == 0 || src.Exotic(ent.target_shape_id) {
                    false
                } else {
                    vc := src.AddInlineProtoCell(ent.shape_id, key_atom)
                    if vc == BuildNoCell || vc == protector.InvalidCellId || !cells.Holds(Assumption(cluster: false, cell: vc)) {
                        false
                    } else {
                        add_vcs[i] = vc
                        true
                    }
                }
            }
            _ { false }
        }
        if !ok {
            return false
        }
    }
    if (has_shared_store || has_func_arm) && b.SiteHolds(helios_ir.CheckKind.CaseMiss) {
        return false
    }
    for i in 0..n {
        if add_vcs[i] != BuildNoCell {
            try b.AddDep(Assumption(cluster: false, cell: add_vcs[i]))
        }
    }
    recv_val := try b.Reg(if is_write { int(ins.operands[0].val) } else { int(ins.operands[1].val) })
    store_val := if is_write { try b.Reg(int(ins.operands[2].val)) } else { helios_ir.NoNode }
    var all_same_arm := !is_define
    if all_same_arm && n > 1 {
        f0 := src.ShapeKind(site.entries[0].shape_id) == LowShapeKind.Function
        for i in 1..n {
            fi := src.ShapeKind(site.entries[i].shape_id) == LowShapeKind.Function
            if !LowPropArmsIdentical(&site.entries[0], &site.entries[i], f0, fi) {
                all_same_arm = false
                break
            }
        }
    }
    tail_generic := b.SiteHolds(helios_ir.CheckKind.IcMiss)
    use_checks := (n == 1 || all_same_arm) && !tail_generic && !is_opt && !b.SiteHolds(helios_ir.CheckKind.Object) && !b.SiteHolds(helios_ir.CheckKind.Shape)
    use_guard_same := !use_checks && all_same_arm && !tail_generic && !is_opt && !b.SiteHolds(helios_ir.CheckKind.Object) &&
        (!has_absent_proto || !b.SiteHolds(helios_ir.CheckKind.CaseMiss))
    if has_absent_proto && !use_checks && b.SiteHolds(helios_ir.CheckKind.CaseMiss) {
        return false
    }

    st.preds.Clear()
    st.dest = dest
    st.gen_block = helios_ir.NoBlock
    st.miss_block = helios_ir.NoBlock
    st.miss = helios_ir.CheckKind.IcMiss
    st.tail_generic = tail_generic

    // GetNamedOpt nullish short-circuit: `o == null ? undefined : o.prop`.
    if is_opt {
        blk := b.Block()
        is_null := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Nullish)), [recv_val][..])
        null_blk := try g.AddBlock()
        non_null_blk := try g.AddBlock()
        _ = try g.SetBranch(blk, is_null, null_blk, non_null_blk)
        undef := try LowWord(g, null_blk, word.Undefined)
        try LowAddPred(st, null_blk, undef)
        b.SetBlock(non_null_blk)
    }

    if use_checks {
        ent := site.entries[0]
        is_func := src.ShapeKind(ent.shape_id) == LowShapeKind.Function
        obj := try LowUnwrapObjIndex(b, g, cells, recv_val)
        var sids: [ic.RayIcPolyMax]u32 = [0; ic.RayIcPolyMax]
        for i in 0..n {
            sids[i] = site.entries[i].shape_id
        }
        sh_extra := try g.AddExtra(sids[0..n])
        try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, obj, sh_extra)
        res := try LowEmitPropBody(b, g, cells, obj, store_val, &ent, is_write, is_func, true)
        if is_get {
            try b.SetReg(int(dest), res)
        }
        return true
    }
    if use_guard_same {
        // Post-slack-shrink straight-line fast path: `CheckKind.Shape` is held after an initial shape shrink,
        // so guard all identical-layout shapes via `LoadField(OffShapeId)` + `Guard(IcMiss)` (J23-safe & LICM-hoistable).
        ent := site.entries[0]
        is_func := src.ShapeKind(ent.shape_id) == LowShapeKind.Function
        obj := try LowUnwrapObjIndex(b, g, cells, recv_val)
        gblk := b.Block()
        shape_v := try LowLoadField(g, gblk, obj, cage.OffShapeId, helios_ir.Rep.Int32)
        k0 := try g.AddImm(gblk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(site.entries[0].shape_id), helios_ir.NoInputs)
        var ok_sh := try g.Add(gblk, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, [shape_v, k0][..])
        for i in 1..n {
            ki := try g.AddImm(gblk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(site.entries[i].shape_id), helios_ir.NoInputs)
            eqi := try g.Add(gblk, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, [shape_v, ki][..])
            ok_sh = try g.Add(gblk, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [ok_sh, eqi][..])
        }
        try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.IcMiss, helios_ir.Op.Guard, ok_sh, 0)
        res := try LowEmitPropBody(b, g, cells, obj, store_val, &ent, is_write, is_func, false)
        if is_get {
            try b.SetReg(int(dest), res)
        }
        return true
    }

    // Single-block branchless polymorphic own-inline load (`Op.LoadPropPoly`; ): eliminates the 11-block CFG
    // cascade for 2..4 non-exotic, non-function `PropKindOwnInline` arms when neither `Object` nor `Shape` is held.
    var use_poly_load := is_get && !is_opt && n >= 2 && n <= ic.RayIcPolyMax && !tail_generic && !has_func_arm &&
        !b.SiteHolds(helios_ir.CheckKind.Object) && !b.SiteHolds(helios_ir.CheckKind.Shape)
    if use_poly_load {
        for i in 0..n {
            ent := site.entries[i]
            if ent.kind != ic.PropKindOwnInline || ent.byte_off < Trunc[u32](layout.ObjectHeaderBytes) {
                use_poly_load = false
                break
            }
        }
    }
    if use_poly_load {
        obj := try LowUnwrapObjIndex(b, g, cells, recv_val)
        var pairs: [LowPolyPairsCap]u32 = [0; LowPolyPairsCap]
        var locs := helios_ir.LocSet.Field(0, Trunc[u32](cage.OffShapeId))
        for i in 0..n {
            pairs[i * 2] = site.entries[i].shape_id
            pairs[i * 2 + 1] = site.entries[i].byte_off
            locs = locs.Union(helios_ir.LocSet.Field(0, site.entries[i].byte_off))
        }
        extra := try g.AddExtra(pairs[0..(n * 2)])
        s := SpecGuard(helios_ir.CheckKind.Shape, helios_ir.Op.LoadPropPoly, obj, extra)
        r := try b.Speculate(g, cells, &s)
        if r.outcome == SpecOutcome.Generic {
            fail LowBad()
        }
        try g.SetLocs(r.node, locs)
        try b.SetReg(int(dest), r.node)
        return true
    }

    // Polymorphic (or GetNamedOpt / held-ledger) branch cascade over up to 4 shapes.
    st.last = true
    fail_tail := try LowFailTarget(st, b, g)
    is_obj := try g.AddImm(b.Block(), helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Object)), [recv_val][..])
    obj_blk := try g.AddBlock()
    _ = try g.SetBranch(b.Block(), is_obj, obj_blk, fail_tail)
    b.SetBlock(obj_blk)
    obj := try g.Add(obj_blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [recv_val][..])
    shape_v := try LowLoadField(g, obj_blk, obj, cage.OffShapeId, helios_ir.Rep.Int32)

    for i in 0..n {
        ent := site.entries[i]
        is_func := src.ShapeKind(ent.shape_id) == LowShapeKind.Function
        cur_blk := b.Block()
        k_sh := try g.AddImm(cur_blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(ent.shape_id), helios_ir.NoInputs)
        eq := try g.Add(cur_blk, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, [shape_v, k_sh][..])
        hit_blk := try g.AddBlock()
        next_blk := if i + 1 < n { try g.AddBlock() } else { fail_tail }
        _ = try g.SetBranch(cur_blk, eq, hit_blk, next_blk)
        b.SetBlock(hit_blk)
        res := try LowEmitPropBody(b, g, cells, obj, store_val, &ent, is_write, is_func, false)
        try LowAddPred(st, b.Block(), res)
        if i + 1 < n {
            b.SetBlock(next_blk)
        }
    }
    if st.gen_block != helios_ir.NoBlock {
        b.SetBlock(st.gen_block)
        try LowEmitGenericCall(st, b, g, ins, helios_ir.Op.CallGeneric, u64(ops.OpCode(ins.op)))
    }
    try LowJoin(st, b, g)
    return true
}

// Emits the memory read or write for one validated `PropIcEntry` arm.
LowEmitPropBody[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, obj: helios_ir.NodeId, val: helios_ir.NodeId, ent: &ic.PropIcEntry, is_set: bool, is_func: bool, mono_checks: bool): layout.CompileError!helios_ir.NodeId {
    if is_func {
        // : guard `OffFunctionFlags == 0` so unmaterialized lazy `.prototype` on functions bails out to Ray.
        fblk := b.Block()
        flags_off := closure.OffFunctionIndex +% 4
        fl := try g.AddImm(fblk, helios_ir.Op.LoadField, helios_ir.Rep.Int32, flags_off, [obj][..])
        try g.SetLocs(fl, helios_ir.LocSet.Field(0, Trunc[u32](flags_off)))
        zero := try g.AddImm(fblk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
        no_lazy := try g.Add(fblk, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, [fl, zero][..])
        try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, no_lazy, 0)
    }
    blk := b.Block()
    if !is_set {
        if ent.kind == ic.PropKindAbsent {
            if ent.chain_len == 1 {
                intr_idx := u64(ent.proto_intrinsic -% 1)
                proto_w := try g.AddImm(blk, helios_ir.Op.LoadIntrinsic, helios_ir.Rep.Tagged, intr_idx, helios_ir.NoInputs)
                try g.SetLocs(proto_w, helios_ir.LocSet.Empty())
                proto_idx := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [proto_w][..])
                if mono_checks {
                    psh_extra := try g.AddExtra([ent.proto_shapes[0]][..])
                    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, proto_idx, psh_extra)
                } else {
                    psh := try LowLoadField(g, blk, proto_idx, cage.OffShapeId, helios_ir.Rep.Int32)
                    want := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(ent.proto_shapes[0]), helios_ir.NoInputs)
                    eq := try g.Add(blk, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, [psh, want][..])
                    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, eq, 0)
                }
            }
            return try LowWord(g, b.Block(), word.Undefined)
        }
        if ent.kind == ic.PropKindProtoInline || ent.kind == ic.PropKindProtoOverflow {
            var cur_blk := blk
            var holder_shape := ent.proto_shapes[0]
            if ent.holder_hops == 2 && ent.win_shape_id > 0 {
                // Guard intermediate intrinsic prototype (hop 0) before loading from holder intrinsic (hop 1).
                mid_intr := u64(ent.win_shape_id -% 1)
                mid_w := try g.AddImm(cur_blk, helios_ir.Op.LoadIntrinsic, helios_ir.Rep.Tagged, mid_intr, helios_ir.NoInputs)
                try g.SetLocs(mid_w, helios_ir.LocSet.Empty())
                mid_idx := try g.Add(cur_blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [mid_w][..])
                if mono_checks {
                    msh_extra := try g.AddExtra([ent.proto_shapes[0]][..])
                    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, mid_idx, msh_extra)
                } else {
                    msh := try LowLoadField(g, cur_blk, mid_idx, cage.OffShapeId, helios_ir.Rep.Int32)
                    mwant := try g.AddImm(cur_blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(ent.proto_shapes[0]), helios_ir.NoInputs)
                    meq := try g.Add(cur_blk, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, [msh, mwant][..])
                    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, meq, 0)
                }
                cur_blk = b.Block()
                holder_shape = ent.proto_shapes[1]
            }
            intr_idx := u64(ent.proto_intrinsic -% 1)
            proto_w := try g.AddImm(cur_blk, helios_ir.Op.LoadIntrinsic, helios_ir.Rep.Tagged, intr_idx, helios_ir.NoInputs)
            try g.SetLocs(proto_w, helios_ir.LocSet.Empty())
            proto_idx := try g.Add(cur_blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [proto_w][..])
            if mono_checks {
                psh_extra := try g.AddExtra([holder_shape][..])
                try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, proto_idx, psh_extra)
            } else {
                psh := try LowLoadField(g, cur_blk, proto_idx, cage.OffShapeId, helios_ir.Rep.Int32)
                want := try g.AddImm(cur_blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(holder_shape), helios_ir.NoInputs)
                eq := try g.Add(cur_blk, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, [psh, want][..])
                try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, eq, 0)
            }
            pblk := b.Block()
            if ent.kind == ic.PropKindProtoOverflow {
                ov := try LowLoadField(g, pblk, proto_idx, cage.OffOverflow, helios_ir.Rep.Index32)
                off := cell.OverflowSlotOffset(ent.overflow_idx)
                return try LowLoadField(g, pblk, ov, off, helios_ir.Rep.Tagged)
            }
            return try LowLoadField(g, pblk, proto_idx, u64(ent.byte_off), helios_ir.Rep.Tagged)
        }
        if ent.kind == ic.PropKindOwnOverflow {
            ov := try LowLoadField(g, blk, obj, cage.OffOverflow, helios_ir.Rep.Index32)
            off := cell.OverflowSlotOffset(ent.overflow_idx)
            return try LowLoadField(g, blk, ov, off, helios_ir.Rep.Tagged)
        }
        off := u64(ent.byte_off)
        n := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, off, [obj][..])
        if ent.kind == ic.PropKindSharedStruct {
            // A36: shared-struct load cannot CSE/hoist across Atomics or Calls and carries LoadSharedMem.
            try g.SetLocs(n, helios_ir.LocSet.Field(0, ent.byte_off).Union(helios_ir.LocSet.TypedArrays()))
            try g.SetFlags(n, helios_ir.LoadSharedMem)
        } else {
            try g.SetLocs(n, helios_ir.LocSet.Field(0, ent.byte_off))
        }
        return n
    }
    // SetNamed / DefineNamed:
    if ent.kind == ic.PropKindSharedStruct {
        // A13: guard value shareability BEFORE mutating SharedStruct slot (04 5.1, J24).
        try LowEmitA13Guard(b, g, cells, val)
        sblk := b.Block()
        off := u64(ent.byte_off)
        n := try g.AddImm(sblk, helios_ir.Op.StoreField, helios_ir.Rep.None, off, [obj, val][..])
        try g.SetLocs(n, helios_ir.LocSet.Field(0, ent.byte_off).Union(helios_ir.LocSet.TypedArrays()))
        try g.SetFlags(n, helios_ir.StoreBarrier | helios_ir.StoreSharedStruct)
        return val
    }
    if ent.kind == ic.PropKindOwnOverflow {
        ov := try LowLoadField(g, blk, obj, cage.OffOverflow, helios_ir.Rep.Index32)
        off := cell.OverflowSlotOffset(ent.overflow_idx)
        n := try g.AddImm(blk, helios_ir.Op.StoreField, helios_ir.Rep.None, off, [ov, val][..])
        try g.SetLocs(n, helios_ir.LocSet.Field(0, Trunc[u32](off)))
        try g.SetFlags(n, helios_ir.StoreBarrier)
        return val
    }
    // : write the new property slot BEFORE publishing `target_shape_id` (01 O2 / GC initialization invariant).
    off := u64(ent.byte_off)
    n := try g.AddImm(blk, helios_ir.Op.StoreField, helios_ir.Rep.None, off, [obj, val][..])
    try g.SetLocs(n, helios_ir.LocSet.Field(0, ent.byte_off))
    try g.SetFlags(n, helios_ir.StoreBarrier)
    if ent.kind == ic.PropKindAddInline || ent.kind == ic.PropKindDefineInline {
        id := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(ent.target_shape_id), helios_ir.NoInputs)
        sh_st := try g.AddImm(blk, helios_ir.Op.StoreField, helios_ir.Rep.None, cage.OffShapeId, [obj, id][..])
        try g.SetLocs(sh_st, helios_ir.LocSet.Field(0, Trunc[u32](cage.OffShapeId)))
    }
    return val
}

// Emits a `BrandSlot` inline native member load or store (`06 B11`, , ): registers realm VC4 dep,
// guards receiver shape (proving no own shadow) + `CheckBrandRange`, then emits `LoadField`/`StoreField` on `obj`.
LowEmitBrandAccessor[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr, ba: LowBrandAccessor, is_set: bool): layout.CompileError!bool {
    try b.AddDep(Assumption(cluster: false, cell: ba.validity_cell))
    recv_val := try b.Reg(if is_set { int(ins.operands[0].val) } else { int(ins.operands[1].val) })
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, recv_val, u64(u8(helios_ir.TagKind.Object)))
    obj := try g.Add(b.Block(), helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [recv_val][..])
    sh_extra := try g.AddExtra([ba.shape_id][..])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, obj, sh_extra)
    range_imm := (u64(ba.brand_lo) << 32) | u64(ba.brand_hi)
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.BrandRange, helios_ir.Op.CheckBrandRange, obj, range_imm)
    blk := b.Block()
    off := u64(ba.member_off)
    if is_set {
        val := try b.Reg(int(ins.operands[2].val))
        n := try g.AddImm(blk, helios_ir.Op.StoreField, helios_ir.Rep.None, off, [obj, val][..])
        try g.SetLocs(n, helios_ir.LocSet.Field(0, ba.member_off))
        try g.SetFlags(n, helios_ir.StoreBarrier)
        return true
    }
    n := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, off, [obj][..])
    try g.SetLocs(n, helios_ir.LocSet.Field(0, ba.member_off))
    try b.SetReg(int(ins.operands[0].val), n)
    return true
}

// ---- RayIcCache Keyed Lowering (Dense Arrays, TypedArrays, SharedArrays) ----

// True when `k` is a dense lattice elements kind whose slot width & hole semantics match `LoadElement`/`StoreElement`
// (, , `isel_pat_mem.mk:IselElemCell`): `KindPackedInt32`, `KindPackedRef32`, `KindPackedDouble`,
// `KindPackedAny`, and load-only `KindHoleyAny`.
LowIsSupportedDenseElemKind(k: u8, is_set: bool): bool {
    return match k {
        elements.KindPackedInt32 | elements.KindPackedRef32 | elements.KindPackedDouble | elements.KindPackedAny { true }
        elements.KindHoleyAny { !is_set }
        _ { false }
    }
}

// Emits eager `SharedArrayBuffer` backing-store guards (`OffTaBuffer` -> `CheckShape(buf_shape_id)` ->
// `OffBufferMeta & 0xFFFF_FFFF == store_idx`) and returns the `CageMask`-protected data-cage base offset
// `CageMask(data_offset + OffTaByteOffset, DataCageMask)` (, `J35`).
LowEmitSabBase[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, ta: helios_ir.NodeId, db: LowDataBufferInfo): layout.CompileError!helios_ir.NodeId {
    var blk := b.Block()
    buf_w := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, typedarray.OffTaBuffer, [ta][..])
    try g.SetLocs(buf_w, helios_ir.LocSet.BufferState())
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, buf_w, u64(u8(helios_ir.TagKind.Object)))
    blk = b.Block()
    buf := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [buf_w][..])
    buf_sh_extra := try g.AddExtra([db.buf_shape_id][..])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, buf, buf_sh_extra)
    blk = b.Block()
    meta := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Word64, buffer.OffBufferMeta, [buf][..])
    try g.SetLocs(meta, helios_ir.LocSet.BufferState())
    lo32 := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0xFFFF_FFFF, helios_ir.NoInputs)
    sid := try g.Add(blk, helios_ir.Op.Word64And, helios_ir.Rep.Word64, [meta, lo32][..])
    want_sid := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, u64(db.store_idx), helios_ir.NoInputs)
    same_sid := try g.Add(blk, helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, [sid, want_sid][..])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, same_sid, 0)
    blk = b.Block()
    byte_off := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Word64, typedarray.OffTaByteOffset, [ta][..])
    try g.SetLocs(byte_off, helios_ir.LocSet.BufferState())
    store_off := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, db.data_offset, helios_ir.NoInputs)
    raw_base := try g.Add(blk, helios_ir.Op.Word64Add, helios_ir.Rep.Word64, [store_off, byte_off][..])
    return try g.AddImm(blk, helios_ir.Op.CageMask, helios_ir.Rep.Word64, b.DataCageMask(), [raw_base][..])
}

// Lowers `GetKeyed` / `SetKeyed` using live `ic.RayIcCache` `KeyedIcSite` feedback ,
// covering dense arrays, SharedArrayBuffer-backed TypedArrays (`LoadTypedArray`/`StoreTypedArray`),
// and `SharedArray` (`Op.Atomic` + A13).
LowRayKeyed[S: LowSource, V: ValidityCells](st: mut LowState, src: &S, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    is_get := ins.op == ops.Op.GetKeyed
    is_set := ins.op == ops.Op.SetKeyed
    if (!is_get && !is_set) || ins.operand_count != 4 {
        return false
    }
    dest := if is_get { Trunc[u32](ins.operands[0].val) } else { helios_ir.NoReg }
    site := src.RayKeyedSite(b.FnIndex(), b.Pc()) else {
        if LowSiteUnreached(&*b, ins) && !b.SiteHolds(helios_ir.CheckKind.Unreached) {
            return try LowEmitUnreachedExit(b, g, dest)
        }
        return false
    }
    if !site.megamorphic && site.count == 0 {
        if !b.SiteHolds(helios_ir.CheckKind.Unreached) {
            return try LowEmitUnreachedExit(b, g, dest)
        }
        return false
    }
    if site.megamorphic || site.count != 1 {
        // Only specialize clean monomorphic keyed sites with eager checks here; polymorphic/megamorphic stay generic/probe.
        return false
    }
    ent := site.entries[0]
    if ent.shape_id == 0 {
        return false
    }
    if is_set && !ent.writable {
        return false
    }
    // J23: verify every required guard kind is clear in the ledger BEFORE emitting any node.
    if b.SiteHolds(helios_ir.CheckKind.Object) || b.SiteHolds(helios_ir.CheckKind.Int32) ||
        b.SiteHolds(helios_ir.CheckKind.Shape) || b.SiteHolds(helios_ir.CheckKind.Bounds) {
        return false
    }
    sk := src.ShapeKind(ent.shape_id)
    if sk == LowShapeKind.SharedArray {
        return try LowEmitSharedArrayKeyed(b, g, cells, ins, ent.shape_id, is_set)
    }
    if sk == LowShapeKind.TypedArray && builtins.TypedArrayAccessWidth(ent.elem_kind).IsSome() {
        return try LowEmitTypedArrayKeyed(src, b, g, cells, ins, ent.shape_id, ent.elem_kind, is_set)
    }
    if !src.Exotic(ent.shape_id) && LowIsSupportedDenseElemKind(ent.elem_kind, is_set) {
        return try LowEmitDenseArrayKeyed(b, g, cells, ins, ent.shape_id, ent.elem_kind, is_set)
    }
    return false
}

// Lowers monomorphic dense-array `GetKeyed` / `SetKeyed` (`KindPackedInt32`, `KindPackedDouble`, `KindPackedAny`,
// load-only `KindHoleyAny`) into `CheckShape` + `CheckElementsKind` + `elems != 0` guard + `CheckBounds` + mask +
// `LoadElement`/`StoreElement` .
LowEmitDenseArrayKeyed[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr, shape_id: u32, elem_kind: u8, is_set: bool): layout.CompileError!bool {
    if !LowIsSupportedDenseElemKind(elem_kind, is_set) || b.SiteHolds(helios_ir.CheckKind.ElementsKind) || b.SiteHolds(helios_ir.CheckKind.CaseMiss) {
        return false
    }
    cell_t := elements.CellOf(elem_kind)
    holey := elem_kind == elements.KindHoleyAny
    if !is_set && holey && b.SiteHolds(helios_ir.CheckKind.NotHole) {
        return false
    }
    if is_set && cell_t == elements.CellDouble && b.SiteHolds(helios_ir.CheckKind.Number) {
        return false
    }
    recv_val := try b.Reg(if is_set { int(ins.operands[0].val) } else { int(ins.operands[1].val) })
    key_val := try b.Reg(if is_set { int(ins.operands[1].val) } else { int(ins.operands[2].val) })
    store_val := if is_set { try b.Reg(int(ins.operands[2].val)) } else { helios_ir.NoNode }

    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, recv_val, u64(u8(helios_ir.TagKind.Object)))
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, key_val, u64(u8(helios_ir.TagKind.Int32)))
    // Check stored value representation BEFORE any store (J24).
    var unboxed_val := store_val
    if is_set && cell_t == elements.CellInt32 {
        try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, store_val, u64(u8(helios_ir.TagKind.Int32)))
        unboxed_val = try g.Add(b.Block(), helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [store_val][..])
    } else if is_set && cell_t == elements.CellRef32 {
        try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, store_val, u64(u8(helios_ir.TagKind.Object)))
        unboxed_val = try g.Add(b.Block(), helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [store_val][..])
    } else if is_set && cell_t == elements.CellDouble {
        try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Number, helios_ir.Op.CheckTag, store_val, u64(u8(helios_ir.TagKind.Number)))
        unboxed_val = try g.Add(b.Block(), helios_ir.Op.UnboxFloat64, helios_ir.Rep.Float64, [store_val][..])
    }
    var blk := b.Block()
    obj := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [recv_val][..])
    idx := try g.Add(blk, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [key_val][..])
    sh_extra := try g.AddExtra([shape_id][..])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, obj, sh_extra)
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.ElementsKind, helios_ir.Op.CheckElementsKind, obj, u64(elem_kind))
    blk = b.Block()
    elems := try LowLoadField(g, blk, obj, cage.OffElements, helios_ir.Rep.Index32)
    // : empty arrays (`[]`) have `OffElements == 0`; guard non-zero before reading `OffStoreLength` (no null-region fault).
    elems_w := try g.Add(blk, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, [elems][..])
    zero_w := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
    is_null := try g.Add(blk, helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, [elems_w, zero_w][..])
    non_null := try g.Add(blk, helios_ir.Op.BitNot, helios_ir.Rep.Bit, [is_null][..])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, non_null, 0)
    blk = b.Block()
    len_i := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Int32, elements.OffStoreLength, [elems][..])
    try g.SetLocs(len_i, helios_ir.LocSet.Lengths())
    len_u := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [len_i][..])
    try LowEmitCheck2(b, g, cells, helios_ir.CheckKind.Bounds, helios_ir.Op.CheckBounds, idx, len_u)
    blk = b.Block()
    len_w := try g.Add(blk, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, [len_u][..])
    masked_idx := try LowMaskElemIdx(&*b, g, blk, idx, len_w)
    locs := helios_ir.LocSet.Elements(elem_kind)

    if is_set {
        st_n := try g.AddImm(blk, helios_ir.Op.StoreElement, helios_ir.Rep.None, u64(elem_kind), [elems, masked_idx, unboxed_val][..])
        try g.SetLocs(st_n, locs)
        if g.RepOf(unboxed_val).IsReference() {
            try g.SetFlags(st_n, helios_ir.StoreBarrier)
        }
        return true
    }
    rep := if cell_t == elements.CellInt32 {
        helios_ir.Rep.Int32
    } else if cell_t == elements.CellRef32 {
        helios_ir.Rep.Index32
    } else if cell_t == elements.CellDouble {
        helios_ir.Rep.Float64
    } else {
        helios_ir.Rep.Tagged
    }
    ld := try g.AddImm(blk, helios_ir.Op.LoadElement, rep, u64(elem_kind), [elems, masked_idx][..])
    try g.SetLocs(ld, locs)
    var boxed := ld
    if rep == helios_ir.Rep.Int32 {
        boxed = try g.Add(blk, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [ld][..])
    } else if rep == helios_ir.Rep.Index32 {
        boxed = try g.AddImm(blk, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [ld][..])
    } else if rep == helios_ir.Rep.Float64 {
        boxed = try g.Add(blk, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, [ld][..])
    } else if holey {
        try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.NotHole, helios_ir.Op.CheckNotHole, ld, 0)
    }
    try b.SetReg(int(ins.operands[0].val), boxed)
    return true
}

// Lowers monomorphic `SharedArrayBuffer`-backed TypedArray `GetKeyed` / `SetKeyed` into buffer-backing guards +
// `CheckNotDetached` + `CheckBounds` + Spectre/Cage mask + `LoadTypedArray` / `StoreTypedArray` .
// Unshared object-cage `ArrayBuffer` views and `Uint8ClampedArray` stores stay on generic lowering.
LowEmitTypedArrayKeyed[S: LowSource, V: ValidityCells](src: &S, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr, shape_id: u32, elem_kind: u8, is_set: bool): layout.CompileError!bool {
    if builtins.IsBigIntTypedKind(elem_kind) || (is_set && elem_kind == elements.KindTypedUint8Clamped) {
        // BigInt64/BigUint64 need BigInt boxing; Uint8ClampedArray stores need [0, 255] clamping .
        return false
    }
    db := src.DataBufferFeedback(b.FnIndex(), b.Pc()) else { return false }
    if db.buf_shape_id == 0 || !src.IsSharedArrayBufferShape(db.buf_shape_id) {
        return false
    }
    if b.SiteHolds(helios_ir.CheckKind.ElementsKind) || b.SiteHolds(helios_ir.CheckKind.NotDetached) || b.SiteHolds(helios_ir.CheckKind.CaseMiss) {
        return false
    }
    is_float := elem_kind == elements.KindTypedFloat32 || elem_kind == elements.KindTypedFloat64
    is_u32 := elem_kind == elements.KindTypedUint32
    if is_set && b.SiteHolds(helios_ir.CheckKind.Number) {
        return false
    }
    recv_val := try b.Reg(if is_set { int(ins.operands[0].val) } else { int(ins.operands[1].val) })
    key_val := try b.Reg(if is_set { int(ins.operands[1].val) } else { int(ins.operands[2].val) })
    store_val := if is_set { try b.Reg(int(ins.operands[2].val)) } else { helios_ir.NoNode }

    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, recv_val, u64(u8(helios_ir.TagKind.Object)))
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, key_val, u64(u8(helios_ir.TagKind.Int32)))
    var unboxed_val := store_val
    if is_set {
        if is_float {
            try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Number, helios_ir.Op.CheckTag, store_val, u64(u8(helios_ir.TagKind.Number)))
            unboxed_val = try g.Add(b.Block(), helios_ir.Op.UnboxFloat64, helios_ir.Rep.Float64, [store_val][..])
        } else {
            try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, store_val, u64(u8(helios_ir.TagKind.Int32)))
            unboxed_val = try g.Add(b.Block(), helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [store_val][..])
        }
    }
    var blk := b.Block()
    obj := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [recv_val][..])
    idx := try g.Add(blk, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [key_val][..])
    sh_extra := try g.AddExtra([shape_id][..])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, obj, sh_extra)
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.ElementsKind, helios_ir.Op.CheckElementsKind, obj, u64(elem_kind))
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.NotDetached, helios_ir.Op.CheckNotDetached, obj, 0)
    // : guard `OffTaBuffer` is the expected `SharedArrayBuffer` & `SharedStore` and compute real data-cage base.
    base_off := try LowEmitSabBase(b, g, cells, obj, db)
    blk = b.Block()
    len_w := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Word64, typedarray.OffTaArrayLength, [obj][..])
    try g.SetLocs(len_w, helios_ir.LocSet.BufferState())
    // Guard fixed-length TypedArray (not AutoLength) and u32-bounded length before truncating to Uint32.
    max_u32 := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0xFFFF_FFFF, helios_ir.NoInputs)
    in_u32 := try g.Add(blk, helios_ir.Op.Word64Le, helios_ir.Rep.Bit, [len_w, max_u32][..])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, in_u32, 0)
    blk = b.Block()
    len_i := try g.Add(blk, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [len_w][..])
    len_u := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [len_i][..])
    try LowEmitCheck2(b, g, cells, helios_ir.CheckKind.Bounds, helios_ir.Op.CheckBounds, idx, len_u)
    blk = b.Block()
    masked_idx := try LowMaskWordIdx(&*b, g, blk, idx, len_w)

    if is_set {
        st_n := try g.AddImm(blk, helios_ir.Op.StoreTypedArray, helios_ir.Rep.None, u64(elem_kind), [base_off, masked_idx, unboxed_val][..])
        try g.SetLocs(st_n, helios_ir.LocSet.TypedArrays())
        return true
    }
    rep := if is_float {
        helios_ir.Rep.Float64
    } else if is_u32 {
        helios_ir.Rep.Uint32
    } else {
        helios_ir.Rep.Int32
    }
    ld := try g.AddImm(blk, helios_ir.Op.LoadTypedArray, rep, u64(elem_kind), [base_off, masked_idx][..])
    try g.SetLocs(ld, helios_ir.LocSet.TypedArrays())
    try g.SetFlags(ld, helios_ir.LoadSharedMem)
    boxed := if is_float {
        try g.Add(blk, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, [ld][..])
    } else if is_u32 {
        try g.Add(blk, helios_ir.Op.BoxUint32, helios_ir.Rep.Tagged, [ld][..])
    } else {
        try g.Add(blk, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [ld][..])
    }
    try b.SetReg(int(ins.operands[0].val), boxed)
    return true
}

// Lowers monomorphic `SharedArray` `GetKeyed` / `SetKeyed` into `CheckBounds` + Spectre/Cage mask + `Op.Atomic`
// (`SharedArrayAtomicKind`) with mandatory A13 value-shareability guard on stores (`04 5.1`, ).
LowEmitSharedArrayKeyed[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr, shape_id: u32, is_set: bool): layout.CompileError!bool {
    if is_set && b.SiteHolds(helios_ir.CheckKind.CaseMiss) {
        return false
    }
    recv_val := try b.Reg(if is_set { int(ins.operands[0].val) } else { int(ins.operands[1].val) })
    key_val := try b.Reg(if is_set { int(ins.operands[1].val) } else { int(ins.operands[2].val) })
    store_val := if is_set { try b.Reg(int(ins.operands[2].val)) } else { helios_ir.NoNode }

    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, recv_val, u64(u8(helios_ir.TagKind.Object)))
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, key_val, u64(u8(helios_ir.TagKind.Int32)))
    if is_set {
        try LowEmitA13Guard(b, g, cells, store_val)
    }
    var blk := b.Block()
    obj := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [recv_val][..])
    idx := try g.Add(blk, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [key_val][..])
    sh_extra := try g.AddExtra([shape_id][..])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, obj, sh_extra)
    blk = b.Block()
    len_w := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Word64, exotic.OffSharedArrayLength, [obj][..])
    try g.SetLocs(len_w, helios_ir.LocSet.Lengths())
    len_i := try g.Add(blk, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [len_w][..])
    len_u := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [len_i][..])
    try LowEmitCheck2(b, g, cells, helios_ir.CheckKind.Bounds, helios_ir.Op.CheckBounds, idx, len_u)
    blk = b.Block()
    masked_idx := try LowMaskWordIdx(&*b, g, blk, idx, len_w)
    // : emit `Index32ToWord64` + `CageMask` immediately adjacent to `Op.Atomic` with zero intervening safepoints.
    raw_base := try g.Add(blk, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, [obj][..])
    base_w := try g.AddImm(blk, helios_ir.Op.CageMask, helios_ir.Rep.Word64, 0xFFFF_FFFF, [raw_base][..])
    locs := helios_ir.LocSet.Field(0, Trunc[u32](exotic.OffSharedArrayElements)).Union(helios_ir.LocSet.TypedArrays())

    if is_set {
        imm := builtins.PackAtomicImm(builtins.AtomicsOp.Store, builtins.SharedArrayAtomicKind, true)
        at := try g.AddImm(blk, helios_ir.Op.Atomic, helios_ir.Rep.Tagged, imm, [base_w, masked_idx, store_val][..])
        try g.SetLocs(at, locs)
        try g.SetFlags(at, helios_ir.StoreBarrier | helios_ir.StoreSharedStruct)
        return true
    }
    imm := builtins.PackAtomicImm(builtins.AtomicsOp.Load, builtins.SharedArrayAtomicKind, false)
    at := try g.AddImm(blk, helios_ir.Op.Atomic, helios_ir.Rep.Tagged, imm, [base_w, masked_idx][..])
    try g.SetLocs(at, locs)
    try g.SetFlags(at, helios_ir.LoadSharedMem)
    try b.SetReg(int(ins.operands[0].val), at)
    return true
}
