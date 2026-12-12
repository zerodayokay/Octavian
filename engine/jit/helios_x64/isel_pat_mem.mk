// Helios O1's selection patterns for addresses, memory, allocation, calls, guards and terminators.
// Calls, allocations, polls, exits and returns are macro instructions (HX20
// expands them, 3.8, 5.9, 5.13): selection copies the lifted instruction's operands to them at their locations, with
// its flags, clobbers and frame state, so the call sequences and their constraints are exactly what linear scan
// allocated around.
//
// The write barrier (CT6.2, CT6.3): a reference store takes `Barrier` right before the store, never after, since the
// barrier's fast path logs the field's old value under marking (snapshot at the beginning) before it is overwritten.
// Its operands are the object's cage index, the stored value and, for an element, the element index; its immediate is
// the field's `MopDisp` (offset, and the index scale). A reference StoreInit is refused until the allocation and
// barrier macros can preserve BR4's old-space generational test without logging stale data. The barrier's
// fast path uses `r11` and its slow path is a call that preserves every allocatable register (status: HX20's
// requirement), so no scratch temporary is live across it.

import helios
import helios_ir
import layout
import oct_object.elements
import masm_x64

// Selects the memory, allocation, call, guard and terminator ops; delegates all extended and vector ops to `IselSelectExt`.
IselSelectMem(st: mut IselSel, op: helios_ir.Op): layout.CompileError!void {
    match op {
        .DecodeIndex {
            d := st.Out()
            x := try st.Reg(st.In(0), false)
            _ = try st.Emit(MopX64.DecodeCage, 0, false)
            try st.Def(d)
            try st.Use(x)
        }
        .AddrAdd { try IselAddrAdd(st) }
        .CageMask { try IselCageMask(st) }
        .IndexClamp { try IselIndexClamp(st) }
        .LoadField { try IselLoadField(st) }
        .StoreField { try IselStoreField(st) }
        .LoadElement { try IselLoadElement(st) }
        .StoreElement { try IselStoreElement(st) }
        .LoadTypedArray { try IselLoadTypedArray(st) }
        .StoreTypedArray { try IselStoreTypedArray(st) }
        .LoadRaw { try IselLoadRaw(st) }
        .StoreRaw { try IselStoreRaw(st) }
        .AllocObject | .AllocArray | .AllocCell { try IselMacro(st, MopX64.AllocInline, st.g.NodeAt(st.node).imm) }
        .CallJs { try IselMacro(st, MopX64.CallJs, st.g.NodeAt(st.node).imm) }
        .CallFast { try IselMacro(st, MopX64.CallFast, st.g.NodeAt(st.node).imm) }
        .CallRuntime | .CallGeneric { try IselMacro(st, MopX64.CallShim, st.g.NodeAt(st.node).imm) }
        .CallStub { try IselMacro(st, MopX64.CallStub, st.g.NodeAt(st.node).imm) }
        .Poll { try IselMacro(st, MopX64.Poll, 0) }
        .CheckShape {
            obj := try st.Reg(st.In(0), false)
            _ = try st.Emit(MopX64.CheckShape, st.g.NodeAt(st.node).imm, true)
            try st.Use(obj)
            try st.FrameUses()
        }
        .LoadPropPoly | .LoadPropMega { try IselLoadProp(st, op) }
        .Guard { try IselGuard(st) }
        .CheckBounds {
            // Exits unless a < b, unsigned.
            c := try IselEmitCmp(st, st.In(0), st.In(1), false, masm_x64.Cond.B)
            _ = try st.Emit(MopX64.ExitIf, u64(u8(c) ^ 1), true)
            try st.FrameUses()
        }
        .Branch { try IselBranch(st) }
        .Jump { try IselMacro(st, MopX64.Jmp, 0) }
        .Return { try IselMacro(st, MopX64.Return, 0) }
        .ReturnSentinel { try IselMacro(st, MopX64.ReturnSentinel, st.g.NodeAt(st.node).imm) }
        .Exit { try IselMacro(st, MopX64.Exit, u64(u8(st.g.NodeAt(st.node).check))) }
        .Switch { try IselMacro(st, MopX64.Switch, st.g.NodeAt(st.node).imm) }
        _ { try IselSelectExt(st, op) }
    }
}

// A macro or terminator row carrying the lifted instruction whole: every operand at its location, with the
// lifted flags, clobbers and frame state.
IselMacro(st: mut IselSel, op: MopX64, imm: u64): layout.CompileError!void {
    idx := try st.Emit(op, imm, true)
    ops := st.lf.Operands(st.cur)
    for k, o in ops {
        loc := st.la.OperandLoc(st.lf, st.cur, k)
        try st.sf.AddOperand(helios_ir.MachOperand(vreg: o.vreg, kind: o.kind, pos: o.pos, constraint: helios_ir.Constraint.Fixed, aux: 0, loc: loc))
        if o.kind == helios_ir.OperandKind.Def && int(o.vreg) < st.m.defat.Len() {
            st.m.defat[int(o.vreg)] = idx
        }
    }
}

// The flags of `c != 0` for a branch or guard on a bit that no compare fused into: `test c, c`, or `cmp [slot], 0`.
IselTestBit(st: mut IselSel, c: IselV): layout.CompileError!void {
    if c.loc.kind == helios_ir.LocKind.Slot {
        _ = try st.Emit(MopX64.Cmp32I, 0, false)
        try st.Use(c)
        return
    }
    r := try st.Reg(c, false)
    _ = try st.Emit(MopX64.Test32, 0, false)
    try st.Use(r)
    try st.Use(r)
}

// `Branch c`: `jcc` on the fused compare's condition, or `test c, c; jne`. Successor 0 is taken when c is 1.
IselBranch(st: mut IselSel): layout.CompileError!void {
    c := st.In(0)
    var cc := masm_x64.Cond.Ne
    if st.fused && st.fused_v == c.v {
        st.fused = false
        cc = Cast[masm_x64.Cond](st.fused_cc)
    } else {
        try IselTestBit(st, c)
    }
    _ = try st.Emit(MopX64.Jcc, u64(u8(cc)), true)
}

// `Guard c`: exits when c is 0: `ExitIf` on the fused compare's condition inverted, or `test c, c; je`.
IselGuard(st: mut IselSel): layout.CompileError!void {
    c := st.In(0)
    var cc := masm_x64.Cond.E
    if st.fused && st.fused_v == c.v {
        st.fused = false
        // The x86 condition codes come in pairs that differ in bit 0 (Intel SDM vol. 2 B.1.4.7).
        cc = Cast[masm_x64.Cond](st.fused_cc ^ 1)
    } else {
        try IselTestBit(st, c)
    }
    _ = try st.Emit(MopX64.ExitIf, u64(u8(cc)), true)
    try st.FrameUses()
}

// `AddrAdd(a, b)`: `lea def, [a + b]`, or `[a + imm]` for a constant b.
IselAddrAdd(st: mut IselSel): layout.CompileError!void {
    d := st.Out()
    a := try st.Reg(st.In(0), false)
    b := st.In(1)
    if imm := st.Imm(b, true) {
        _ = try st.Emit(MopX64.Lea64, MopDisp(imm, 0), false)
        try st.Def(d)
        try st.Use(a)
        return
    }
    bb := try st.Reg(b, false)
    _ = try st.Emit(MopX64.Lea64, MopDisp(IselNoDisp, 0), false)
    try st.Def(d)
    try st.Use(a)
    try st.Use(bb)
}

// `CageMask(a)` (02 C4, J35): `and def, a, imm`, the mask through `r11` when it is wider than a sign-extended imm32.
IselCageMask(st: mut IselSel): layout.CompileError!void {
    wide := IselWide(st.g.RepOf(st.node))
    mask := st.g.NodeAt(st.node).imm
    m := Cast[i64](mask)
    if !wide || (m >= -0x8000_0000 && m <= 0x7FFF_FFFF) {
        try IselBinaryImm(st, if wide { MopX64.And64I } else { MopX64.And32I }, st.In(0), mask & (if wide { 0xFFFF_FFFF_FFFF_FFFF } else { u64(0xFFFF_FFFF) }), false)
        return
    }
    d := st.Out()
    a := st.In(0)
    if a.loc.kind == helios_ir.LocKind.Const {
        try IselMacro(st, MopX64.MemMacro, mask)
        return
    }
    t := try st.Temp(false, helios_ir.Rep.Word64)
    _ = try st.Emit(MopX64.Mov64I, mask, false)
    try st.Def(t)
    _ = try st.Emit(MopX64.And64, 0, false)
    try st.Def(d)
    try st.Use(a)
    try st.Use(t)
}

// `IndexClamp(a, b)` (02 C4, J35): a when a < b unsigned, else 0, branch-free: `mov r11d, 0; cmp a, b; cmovae
// def, r11` (the zero is loaded before the compare, as `mov`, so the flags are the compare's).
IselIndexClamp(st: mut IselSel): layout.CompileError!void {
    wide := IselWide(st.g.RepOf(st.node))
    d := st.Out()
    a := st.In(0)
    b := st.In(1)
    if !a.loc.IsReg() || (b.loc.kind == helios_ir.LocKind.Const && st.Imm(b, wide).IsNone()) {
        try IselMacro(st, MopX64.MemMacro, 0)
        return
    }
    z := try st.Temp(false, helios_ir.Rep.Word64)
    _ = try st.Emit(MopX64.Mov32I, 0, false)
    try st.Def(z)
    if imm := st.Imm(b, wide) {
        _ = try st.Emit(if wide { MopX64.Cmp64I } else { MopX64.Cmp32I }, u64(Trunc[u32](i64(imm))), false)
        try st.Use(a)
    } else {
        _ = try st.Emit(if wide { MopX64.Cmp64 } else { MopX64.Cmp32 }, 0, false)
        try st.Use(a)
        try st.Use(b)
    }
    _ = try st.Emit(if wide { MopX64.Cmov64 } else { MopX64.Cmov32 }, u64(u8(masm_x64.Cond.Ae)), false)
    try st.Def(d)
    try st.Use(a)
    try st.Use(z)
}

// True for the representations a cage field holds in 32 bits.
IselNarrow(rep: helios_ir.Rep): bool {
    return rep == helios_ir.Rep.Int32 || rep == helios_ir.Rep.Uint32 || rep == helios_ir.Rep.Index32 || rep == helios_ir.Rep.Bit
}

// Current field producers supply only an offset. Refuse packed widths until the producers and verifier agree on
// how to encode them ( (3)); truncating here would silently select a width from the value representation.
IselFieldOffset(imm: u64): layout.CompileError!u64 {
    if imm > 0x7FFF_FFFF {
        fail IselUnsupported()
    }
    return imm
}

// `LoadField(obj, off)`: one `mov def, [r14 + obj*8 + off]` (5.13, 3.2), or `MemMacro` for Float64 fields.
IselLoadField(st: mut IselSel): layout.CompileError!void {
    rep := st.g.RepOf(st.node)
    off := try IselFieldOffset(st.g.NodeAt(st.node).imm)
    if IselIsXmm(rep) {
        try IselMacro(st, MopX64.MemMacro, off)
        return
    }
    d := st.Out()
    obj := try st.Reg(st.In(0), false)
    _ = try st.Emit(if IselNarrow(rep) { MopX64.LoadCage32 } else { MopX64.LoadCage64 }, off, false)
    try st.Def(d)
    try st.Use(obj)
}

// `StoreField(obj, v, off)`: the barrier first when the store takes one (CT6, BR4), then `mov [r14 + obj*8 + off], v`.
IselStoreField(st: mut IselSel): layout.CompileError!void {
    nd := st.g.NodeAt(st.node)
    off := try IselFieldOffset(nd.imm)
    obj := st.In(0)
    v := st.In(1)
    rep := st.sf.VregAt(v.v).rep
    if IselIsXmm(rep) {
        try IselMacro(st, MopX64.MemMacro, off)
        return
    }
    barrier := try IselNeedsBarrier(nd.flags, rep)
    if !obj.loc.IsReg() || !v.loc.IsReg() {
        if barrier {
            _ = try st.Emit(MopX64.Barrier, MopDisp(Trunc[i32](off), 0), false)
            try st.Use(obj)
            try st.Use(v)
        }
        try IselMacro(st, MopX64.MemMacro, off)
        return
    }
    o := try st.Reg(obj, false)
    x := try st.Reg(v, false)
    if barrier {
        _ = try st.Emit(MopX64.Barrier, MopDisp(Trunc[i32](off), 0), false)
        try st.Use(o)
        try st.Use(x)
    }
    _ = try st.Emit(if IselNarrow(rep) { MopX64.StoreCage32 } else { MopX64.StoreCage64 }, off, false)
    try st.Use(x)
    try st.Use(o)
}

// Whether a store takes a barrier (CT6.2, 02 BR4). Refuses `StoreInit` on a reference store until `rows_barrier`
// carries an old-vs-nursery placement proof (`tests_rows_isel.mk`).
IselNeedsBarrier(flags: u8, rep: helios_ir.Rep): layout.CompileError!bool {
    is_init := (flags & helios_ir.StoreInit) != 0
    marked := (flags & helios_ir.StoreBarrier) != 0
    if rep.IsReference() && is_init {
        fail IselUnsupported()
    }
    if rep.IsReference() != marked {
        fail IselBad()
    }
    return marked
}

// The cell type of an element access's store of elements kind `kind` (01 E4), checked against
// the accessed value's representation `rep`: Int32 (`CellInt32`), Ref32 (`CellRef32`), Double (`CellDouble`), or Any (`CellAny`).
IselElemCell(kind: u64, rep: helios_ir.Rep): layout.CompileError!u8 {
    if kind > u64(elements.KindHoleyAny) {
        // OCT: a dictionary, arguments, string or typed kind has no lattice slots; the lowering calls for those.
        fail IselUnsupported()
    }
    cell := elements.CellOf(Trunc[u8](kind))
    ok := (cell == elements.CellInt32 && rep == helios_ir.Rep.Int32) ||
        (cell == elements.CellRef32 && rep == helios_ir.Rep.Index32) ||
        (cell == elements.CellDouble && rep == helios_ir.Rep.Float64) ||
        (cell == elements.CellAny && rep == helios_ir.Rep.Tagged)
    if ok {
        return cell
    }
    fail IselUnsupported()
}

// Element `i`'s slot in store `s` as a cage operand's index (01 E3, E11; 12 2.5; 02 C8): the element is slot
// `(start + i) mod 2^32`, at byte `ElemsHeaderBytes + 8 * slot` of the store, so with x = s + slot the access is one
// `[r14 + x*8 + ElemsHeaderBytes]` operand: `mov r11d, [r14 + s*8 + start]`, `add r11d, i` (32-bit: E3's wrap), `add
// r11, s` (both zero-extended, so x < 2^33 and C8's bound holds). Returns the scratch step holding x.
IselElemIndex(st: mut IselSel, s: IselV, i: IselV): layout.CompileError!IselV {
    start := try st.Temp(false, helios_ir.Rep.Int32)
    _ = try st.Emit(MopX64.LoadCage32, Cast[u64](layout.ElemsStart), false)
    try st.Def(start)
    try st.Use(s)
    slot := try st.Chain(start, helios_ir.Rep.Int32)
    if imm := st.Imm(i, false) {
        _ = try st.Emit(MopX64.Add32I, u64(Trunc[u32](i64(imm))), false)
        try st.Def(slot)
        try st.Use(start)
    } else {
        _ = try st.Emit(MopX64.Add32, 0, false)
        try st.Def(slot)
        try st.Use(start)
        try st.Use(i)
    }
    x := try st.Chain(slot, helios_ir.Rep.Word64)
    _ = try st.Emit(MopX64.Add64, 0, false)
    try st.Def(x)
    try st.Use(slot)
    try st.Use(s)
    return x
}

// A Double store's element address `r14 + x*8` in the scratch (an `Addr` used by the next instruction only).
IselElemAddr(st: mut IselSel, x: IselV): layout.CompileError!IselV {
    addr := try st.Chain(x, helios_ir.Rep.Addr)
    _ = try st.Emit(MopX64.DecodeCage, 0, false)
    try st.Def(addr)
    try st.Use(x)
    return addr
}

// `LoadElement(store, i)` of Int32, Ref32, Double, or Any store.
IselLoadElement(st: mut IselSel): layout.CompileError!void {
    d := st.Out()
    s := st.In(0)
    i := st.In(1)
    kind := st.g.NodeAt(st.node).imm
    cell := try IselElemCell(kind, st.g.RepOf(st.node))
    if cell == elements.CellInt32 || cell == elements.CellRef32 || !s.loc.IsReg() {
        try IselMacro(st, MopX64.MemMacro, kind)
        return
    }
    x := try IselElemIndex(st, s, i)
    if cell == elements.CellDouble {
        addr := try IselElemAddr(st, x)
        _ = try st.Emit(MopX64.MovsdLoad, MopDisp(Trunc[i32](layout.ElemsHeaderBytes), 0), false)
        try st.Def(d)
        try st.Use(addr)
        return
    }
    _ = try st.Emit(MopX64.LoadCage64, Cast[u64](layout.ElemsHeaderBytes), false)
    try st.Def(d)
    try st.Use(x)
}

// `StoreElement(store, i, v)` of Int32, Ref32, Double, or Any store: barrier before store (CT6.2, BR4).
IselStoreElement(st: mut IselSel): layout.CompileError!void {
    nd := st.g.NodeAt(st.node)
    s := st.In(0)
    i := st.In(1)
    v := st.In(2)
    rep := st.sf.VregAt(v.v).rep
    cell := try IselElemCell(nd.imm, rep)
    barrier := try IselNeedsBarrier(nd.flags, rep)
    if barrier {
        if cell != elements.CellAny && cell != elements.CellRef32 {
            fail IselUnsupported()
        }
        scale: u8 = if cell == elements.CellRef32 { 2 } else { 3 }
        _ = try st.Emit(MopX64.Barrier, MopDisp(Trunc[i32](layout.ElemsHeaderBytes), scale), false)
        try st.Use(s)
        try st.Use(v)
        try st.Use(i)
    }
    if cell == elements.CellInt32 || cell == elements.CellRef32 || !s.loc.IsReg() || !v.loc.IsReg() {
        try IselMacro(st, MopX64.MemMacro, nd.imm)
        return
    }
    x := try IselElemIndex(st, s, i)
    if cell == elements.CellDouble {
        addr := try IselElemAddr(st, x)
        _ = try st.Emit(MopX64.MovsdStore, MopDisp(Trunc[i32](layout.ElemsHeaderBytes), 0), false)
        try st.Use(v)
        try st.Use(addr)
        return
    }
    _ = try st.Emit(MopX64.StoreCage64, Cast[u64](layout.ElemsHeaderBytes), false)
    try st.Use(v)
    try st.Use(x)
}

// The load row of a raw load of representation `rep`.
IselRawLoad(rep: helios_ir.Rep): MopX64 {
    if IselIsXmm(rep) {
        return MopX64.MovsdLoad
    }
    return if IselNarrow(rep) { MopX64.Load32 } else { MopX64.Load64 }
}

// `LoadRaw(addr, off)`: `mov def, [addr + off]`, or nothing when it folds into the compare right after it.
IselLoadRaw(st: mut IselSel): layout.CompileError!void {
    d := st.Out()
    nd := st.g.NodeAt(st.node)
    off := Cast[i64](nd.imm)
    if off < -0x8000_0000 || off > 0x7FFF_FFFF {
        fail IselUnsupported()
    }
    base := try st.Reg(st.In(0), false)
    addr_imm := MopDisp(Trunc[i32](nd.imm), 0)
    if st.FoldsIntoNext(d, base) {
        st.folded = d.v
        st.folded_base = base
        st.folded_disp = addr_imm
        st.m.dropped[int(d.v)] = true
        return
    }
    _ = try st.Emit(IselRawLoad(st.g.RepOf(st.node)), addr_imm, false)
    try st.Def(d)
    try st.Use(base)
}

// True when the raw load `d` at `base` can fold into the compare right after it (5.13): that compare is its only use,
// of its width, against a non-constant; no move runs between them; and the base is in the same register there.
IselSel.FoldsIntoNext(mut self, d: IselV, base: IselV): bool {
    rep := self.g.RepOf(self.node)
    nx := self.cur + 1
    if IselIsXmm(rep) || self.m.uses[int(d.v)] != 1 || int(nx) >= self.lf.InstCount() || base.loc.kind != helios_ir.LocKind.Gpr || int(base.v) >= self.lf.VregCount() {
        return false
    }
    n := self.lf.InstAt(nx).node
    if n == helios_ir.NoNode || int(n) >= self.g.NodeCount() || self.g.NodeAt(n).block != self.g.NodeAt(self.node).block {
        return false
    }
    wide := match self.g.Op(n) {
        .Word64Eq | .Word64Lt | .Word64Le | .TaggedEq { true }
        .Int32Eq | .Int32Ne | .Int32Lt | .Int32Le | .Uint32Eq | .Uint32Lt | .Uint32Le { false }
        _ { return false }
    }
    if wide != IselWide(rep) {
        return false
    }
    ops := self.lf.Operands(nx)
    if ops.Len() < 2 {
        return false
    }
    other := if ops[0].vreg == d.v { ops[1].vreg } else { ops[0].vreg }
    if (ops[0].vreg == d.v) == (ops[1].vreg == d.v) || self.lf.VregAt(other).konst != helios_ir.NoConst {
        return false
    }
    if self.la.MovesAt(helios_ir.PointAfter(self.cur)).Len() != 0 || self.la.MovesAt(helios_ir.PointBefore(nx)).Len() != 0 {
        return false
    }
    return self.LocationAtNext(base.v, helios_ir.PointBefore(nx)).Same(base.loc)
}

// `StoreRaw(addr, v, off)`: `mov [addr + off], v` (a raw internal word: no barrier, BR4).
IselStoreRaw(st: mut IselSel): layout.CompileError!void {
    nd := st.g.NodeAt(st.node)
    addr := st.In(0)
    v := st.In(1)
    rep := st.sf.VregAt(v.v).rep
    if rep.IsReference() || (nd.flags & helios_ir.StoreBarrier) != 0 {
        // OCT: raw stores cannot name the cage index that either reference barrier needs (CT6.3, BR4).
        fail IselUnsupported()
    }
    off := Cast[i64](nd.imm)
    if off < -0x8000_0000 || off > 0x7FFF_FFFF {
        fail IselUnsupported()
    }
    if !addr.loc.IsReg() && !v.loc.IsReg() {
        try IselMacro(st, MopX64.MemMacro, nd.imm)
        return
    }
    x := try st.Reg(v, IselIsXmm(rep))
    a := try st.Reg(addr, false)
    op := if IselIsXmm(rep) { MopX64.MovsdStore } else if IselNarrow(rep) { MopX64.Store32 } else { MopX64.Store64 }
    _ = try st.Emit(op, MopDisp(Trunc[i32](nd.imm), 0), false)
    try st.Use(x)
    try st.Use(a)
}

// Typed-array elements kind codes (01 E4, elements.mk). Float16 (19) is unsupported.
const TypedKindInt8: u64 = 12
const TypedKindUint8: u64 = 13
const TypedKindUint8Clamped: u64 = 14
const TypedKindInt16: u64 = 15
const TypedKindUint16: u64 = 16
const TypedKindInt32: u64 = 17
const TypedKindUint32: u64 = 18
const TypedKindFloat32: u64 = 20
const TypedKindFloat64: u64 = 21
const TypedKindBigInt64: u64 = 22
const TypedKindBigUint64: u64 = 23

// Validates `kind` and `rep` for a typed-array access; Float16 (19) and unknown kinds fail closed (`IselUnsupported`).
// Supports both data-cage (`SharedArrayBuffer`) and unshared object-cage (`TypedKindObjCageBit`) immediates.
IselTypedKindValid(kind: u64, rep: helios_ir.Rep): layout.CompileError!void {
    if (kind & helios.TypedKindObjCageBit) != 0 {
        if (kind >> helios.TypedKindOffsetShift) > helios.TypedMaxUnsharedByteOffset {
            fail IselUnsupported()
        }
    } else if kind > helios.TypedKindRawMask {
        fail IselUnsupported()
    }
    raw_kind := kind & helios.TypedKindRawMask
    if raw_kind == TypedKindFloat32 || raw_kind == TypedKindFloat64 {
        return
    }
    if IselIsXmm(rep) {
        fail IselUnsupported()
    }
    match raw_kind {
        TypedKindInt8 | TypedKindUint8 | TypedKindUint8Clamped |
            TypedKindInt16 | TypedKindUint16 | TypedKindInt32 | TypedKindUint32 |
            TypedKindBigInt64 | TypedKindBigUint64 {}
        _ { fail IselUnsupported() }
    }
}

// `LoadTypedArray(base, idx) #kind` across widths 1/2/4/8 via `MemMacro` with data-cage base (`Abs64Cluster`).
IselLoadTypedArray(st: mut IselSel): layout.CompileError!void {
    kind := st.g.NodeAt(st.node).imm
    rep := st.g.RepOf(st.node)
    try IselTypedKindValid(kind, rep)
    try IselMacro(st, MopX64.MemMacro, kind)
}

// `StoreTypedArray(base, idx, val) #kind` across widths 1/2/4/8 via `MemMacro` with data-cage base & NaN canonicalization (J6).
IselStoreTypedArray(st: mut IselSel): layout.CompileError!void {
    nd := st.g.NodeAt(st.node)
    kind := nd.imm
    val_op := st.In(2)
    rep := st.sf.VregAt(val_op.v).rep
    if rep.IsReference() || (nd.flags & helios_ir.StoreBarrier) != 0 {
        fail IselBad()
    }
    try IselTypedKindValid(kind, rep)
    try IselMacro(st, MopX64.MemMacro, kind)
}
