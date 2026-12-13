// Why: The inline capture limit changes the physical location of every
// capture, including the first slot of an overflowing function.
// What: Closure, cell, new-target and temporal dead zone lowering.
// How: Use the verified lexical capture count to select the CL1 inline
// slots or the CL7 capture list before loading a value or a cell.

import helios_ir
import layout
import oct_front.lumen
import oct_heap.word
import oct_object.closure

// Emits a branch-to-eager-exit TDZ hole guard (`TagTest(Hole)` -> `Exit(NotHole, eager)` on hole, else continue),
// avoiding `CallGeneric` so checked cell ops work inside inlined frames as well (`CL3`, `J24`).
LowEmitHoleGuard(b: mut Builder, g: mut helios_ir.Graph, val: helios_ir.NodeId): layout.CompileError!void {
    blk := b.Block()
    is_hole := try g.AddImm(blk, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Hole)), &[val])
    hole_blk := try g.AddBlock()
    ok_blk := try g.AddBlock()
    _ = try g.SetBranch(blk, is_hole, hole_blk, ok_blk)
    fs := try b.EagerState(g)
    _ = try g.SetExit(hole_blk, helios_ir.CheckKind.NotHole, fs)
    b.SetBlock(ok_blk)
}

// A closure keeps at most MaxInlineCaptures lexical captures inline.
// The class element plan, when present, follows the lexical storage.
// The slot-to-cell links are immutable even when the cell value changes.
struct CaptureBase {
    idx: helios_ir.NodeId
    offset: u64
}

CaptureBase.Load(&self, g: mut helios_ir.Graph, blk: helios_ir.BlockId, j: u32): layout.CompileError!helios_ir.NodeId {
    off := self.offset +% (u64(j) << 3)
    n := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, off, &[self.idx])
    try g.SetLocs(n, helios_ir.LocSet.Empty())
    return n
}

LowCaptureBase(b: &Builder, g: mut helios_ir.Graph): layout.CompileError!CaptureBase {
    blk := b.Block()
    idx := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[b.callee])
    inline_base := CaptureBase(idx: idx, offset: closure.OffFirstCapture)
    if b.Record().captures.Len() <= Cast[int](closure.MaxInlineCaptures) {
        return inline_base
    }
    list := try inline_base.Load(g, blk, 0)
    list_idx := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[list])
    return CaptureBase(idx: list_idx, offset: closure.OffCaptureListWords)
}

// `CreateClosure d, k`: gathers explicit SSA inputs for each inline capture (`ParentReg`/`ParentCell`
// from `b.Reg`, `ParentCapture` from the parent lexical storage) and emits a safepoint `CallFast`
// to `HeliosClusterCreateClosure` with `LowHostCreateClosureBit | child_fn_index`.
LowEmitCreateClosure[S: LowSource](st: mut LowState, src: &S, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.operand_count < 2 || ins.operand_count > 3 || ins.operands[1].val < 0 {
        return false
    }
    ent := b.Record().consts.Get(Trunc[u32](ins.operands[1].val)) else { return false }
    if ent.tag != lumen.ConstTag.Function {
        return false
    }
    child_fn := ent.u32_a
    if (child_fn & ~LowHostCreateClosureFnMask) != 0 {
        return false
    }
    desc := src.ClosureDesc(child_fn) else { return false }
    if desc.captures.Len() > Cast[int](closure.MaxInlineCaptures) {
        return false
    }
    var needs_callee := false
    for d in desc.captures {
        match d.src_kind {
            .ParentReg | .ParentCell {}
            .ParentCapture {
                if b.callee == helios_ir.NoNode {
                    return false
                }
                needs_callee = true
            }
            _ { return false }
        }
    }
    blk := b.Block()
    undef := try LowWord(g, blk, word.Undefined)
    hdr0 := if b.callee != helios_ir.NoNode { b.callee } else { undef }
    var base := CaptureBase(idx: helios_ir.NoNode, offset: 0)
    if needs_callee {
        base = try LowCaptureBase(&*b, g)
    }
    st.args.Clear()
    st.args.Push(hdr0) else { fail LowOom() }
    st.args.Push(undef) else { fail LowOom() }
    for d in desc.captures {
        v := match d.src_kind {
            .ParentReg | .ParentCell { try b.Reg(int(d.index)) }
            .ParentCapture { try base.Load(g, blk, d.index) }
            _ { return false }
        }
        st.args.Push(v) else { fail LowOom() }
    }
    dest := Trunc[u32](ins.operands[0].val)
    imm := LowHostEntryBit | u64(LowHostCreateClosureBit | child_fn)
    flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow
    c := try b.Call(g, helios_ir.Op.CallFast, imm, st.args.Items(), flags, dest)
    try b.SetReg(int(dest), c)
    return true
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
    cell := try g.Add(blk, helios_ir.Op.AllocCell, helios_ir.Rep.Index32, &[init_v])
    boxed := try g.AddImm(blk, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), &[cell])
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
    cell_idx := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[cell_w])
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
    cell_idx := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[cell_w])
    if checked {
        cur := try LowLoadField(g, blk, cell_idx, u64(layout.CaptureCellValue), helios_ir.Rep.Tagged)
        try LowEmitHoleGuard(b, g, cur)
    }
    sblk := b.Block()
    n := try g.AddImm(sblk, helios_ir.Op.StoreField, helios_ir.Rep.None, u64(layout.CaptureCellValue), &[cell_idx, val])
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

// `LdCapture d, n`: reads immutable by-value capture slot `n` from its verified storage.
LowEmitLdCapture(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.operand_count != 2 || b.callee == helios_ir.NoNode || ins.operands[1].val < 0 {
        return false
    }
    cap_idx := Trunc[u32](ins.operands[1].val)
    base := try LowCaptureBase(&*b, g)
    val := try base.Load(g, b.Block(), cap_idx)
    try b.SetReg(int(ins.operands[0].val), val)
    return true
}

// `LdCell d, n` and `LdCellChecked d, n`: loads capture cell reference from `b.callee`, then reads `CaptureCellValue`.
LowEmitLdCell(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, checked: bool): layout.CompileError!bool {
    if ins.operand_count != 2 || b.callee == helios_ir.NoNode || ins.operands[1].val < 0 {
        return false
    }
    cap_idx := Trunc[u32](ins.operands[1].val)
    blk := b.Block()
    base := try LowCaptureBase(&*b, g)
    cell_w := try base.Load(g, blk, cap_idx)
    cell_idx := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[cell_w])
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
    val := try b.Reg(int(ins.operands[1].val))
    blk := b.Block()
    base := try LowCaptureBase(&*b, g)
    cell_w := try base.Load(g, blk, cap_idx)
    cell_idx := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[cell_w])
    if checked {
        cur := try LowLoadField(g, blk, cell_idx, u64(layout.CaptureCellValue), helios_ir.Rep.Tagged)
        try LowEmitHoleGuard(b, g, cur)
    }
    sblk := b.Block()
    n := try g.AddImm(sblk, helios_ir.Op.StoreField, helios_ir.Rep.None, u64(layout.CaptureCellValue), &[cell_idx, val])
    try g.SetLocs(n, helios_ir.LocSet.Field(0, Trunc[u32](layout.CaptureCellValue)))
    try g.SetFlags(n, helios_ir.StoreBarrier)
    return true
}
