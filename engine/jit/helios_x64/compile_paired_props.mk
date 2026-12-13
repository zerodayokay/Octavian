// Why: Adjacent field reads from one object see the same shape.
// What: Share the dispatch for two polymorphic inline data loads.
// How: Require identical shape lists on the same receiver. The only miss
// precedes the first load. Register moves still run between the loads.

import helios_ir
import layout
import masm_x64

// Each arm consists of a shape ID followed by its inline byte offset.
const PipeMaxInlineArms: int = 16
const PipeMaxInlineOffset: u32 = 0x7FFF_FFFF

PipeCanPairProps(ctx: &PipeEmitCtx, ii: u32): bool {
    f := ctx.f
    first := f.InstAt(ii)
    second := f.InstAt(ii + 1)
    if first.op != u16(MopX64.LoadPropPoly) || second.op != u16(MopX64.LoadPropPoly) {
        return false
    }
    for at in ii..ii + 2 {
        ins := f.InstAt(at)
        desc := ctx.exits.DescriptorOf(at)
        if desc == helios_ir.NoMachIndex || int(desc) >= ctx.exit_labels.Len() ||
            ins.node == helios_ir.NoNode || int(ins.node) >= ctx.g.NodeCount() ||
            ctx.g.Op(ins.node) != helios_ir.Op.LoadPropPoly ||
            ctx.g.InputCount(ins.node) != 1 || f.Operands(at).Len() < 2 {
            return false
        }
        for k in 0..2 {
            loc := ctx.al.OperandLoc(f, at, k)
            if loc.kind != helios_ir.LocKind.Gpr || loc.Gpr() == helios_ir.Gpr.R11 || IselBadLocation(loc) {
                return false
            }
        }
    }
    obj := ctx.al.OperandLoc(f, ii, 0)
    if ctx.g.Input(first.node, 0) != ctx.g.Input(second.node, 0) ||
        f.Operands(ii)[0].vreg != f.Operands(ii + 1)[0].vreg ||
        !obj.Same(ctx.al.OperandLoc(f, ii + 1, 0)) || obj.Same(ctx.al.OperandLoc(f, ii, 1)) {
        return false
    }
    a := ctx.g.ExtraRun(first.imm)
    b := ctx.g.ExtraRun(second.imm)
    if a.Len() != b.Len() || a.Len() < 2 || (a.Len() & 1) != 0 || a.Len() > 2 * PipeMaxInlineArms {
        return false
    }
    for k in 0..(a.Len() / 2) {
        offset := b[k * 2 + 1]
        if a[k * 2] != b[k * 2] || offset < Trunc[u32](layout.ObjectHeaderBytes) || offset > PipeMaxInlineOffset {
            return false
        }
    }
    return true
}

// A valid field follows the object header, so zero means a single load.
PipeEmitPolyHit(
    e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc,
    ii: u32, obj: masm_x64.Gpr, dst: masm_x64.Gpr, offset: u32, next: u32,
): layout.CompileError!void {
    base := masm_x64.Gpr.R14
    scale := masm_x64.Scale.S8
    w := masm_x64.Width.W64
    e.MovRM(w, dst, masm_x64.Mem.Indexed(base, obj, scale, Trunc[i32](offset)))
    if next != 0 {
        try PipeEmitMovesAt(e, f, al, helios_ir.PointAfter(ii))
        try PipeEmitMovesAt(e, f, al, helios_ir.PointBefore(ii + 1))
        r := PipeMasmGpr(al.OperandLoc(f, ii + 1, 1).Gpr())
        e.MovRM(w, r, masm_x64.Mem.Indexed(base, obj, scale, Trunc[i32](next)))
    }
}
