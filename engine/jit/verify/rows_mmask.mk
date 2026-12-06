// Why: instruction selection must preserve CageMask and IndexClamp masking down to machine memory operands.
//
// What: MmaskFinding, MmaskCheck, and MmaskVerify.
//
// How: tracks vregs defined by CageMask/IndexClamp and their copies or safe conversions in MachFunc
// and verifies every element access and indexed/lea-addressed memory op reads a masked index.

import helios_ir
import helios_x64
import layout

/// One J35 finding: the access (or the element node's last instruction) and its unmasked index's vreg.
export struct MmaskFinding {
    /// The access instruction.
    export inst: u32
    /// The index's vreg.
    export vreg: helios_ir.Vreg
}

// The most copies and conversions between a mask and its use (selection emits one instruction per conversion node).
const MmaskMaxHops: int = 8

// The base operand's position in a general address access, or -1 for non-access rows.
MmaskBaseAt(op: u16): int {
    info := helios_x64.MopInfoOfTag(op) else { return -1 }
    if info.op == helios_x64.MopX64.Lea32 || info.op == helios_x64.MopX64.Lea64 {
        return -1
    }
    // The address's base, then the index, follow: a def or value (DA, UA, Cmp*M), a def and a value (Xchg, LockXadd),
    // a def, the expected value and the new one (LockCmpxchg).
    return match info.op {
        .Cmp32M | .Cmp64M { 1 }
        .Xchg32 | .Xchg64 | .LockXadd32 | .LockXadd64 { 2 }
        .LockCmpxchg32 | .LockCmpxchg64 { 3 }
        _ {
            if info.shape != helios_x64.MopShape.DA && info.shape != helios_x64.MopShape.UA {
                return -1
            }
            1
        }
    }
}

// JAe / CMOVAE's unsigned-above-or-equal condition code (Intel SDM 2: CMOVcc).
const MmaskAe: u64 = 3

// True when instruction `d` is the selected mask of node `n`: its own `and` or clamp `cmov`.
MmaskIsMaskInst(f: &helios_ir.MachFunc, g: &helios_ir.Graph, defs: []u32, d: u32, n: helios_ir.NodeId): bool {
    ins := f.InstAt(d)
    if ins.node != n {
        return false
    }
    operands := f.Operands(d)
    if g.Op(n) == helios_ir.Op.CageMask {
        mask := g.NodeAt(n).imm
        if ins.op == u16(helios_x64.MopX64.And64I) {
            return operands.Len() == 2 && Cast[u64](i64(Trunc[i32](ins.imm))) == mask
        }
        if ins.op != u16(helios_x64.MopX64.And64) || operands.Len() != 3 {
            return false
        }
        imm := defs[int(operands[2].vreg)]
        return imm != helios_ir.NoMachIndex && f.InstAt(imm).op == u16(helios_x64.MopX64.Mov64I) && f.InstAt(imm).imm == mask
    }
    if ins.op != u16(helios_x64.MopX64.Cmov64) || ins.imm != MmaskAe || operands.Len() != 3 || d == 0 ||
        g.InputCount(n) != 2 || operands[1].vreg != g.Input(n, 0) {
        return false
    }
    zero := defs[int(operands[2].vreg)]
    if zero == helios_ir.NoMachIndex || f.InstAt(zero).op != u16(helios_x64.MopX64.Mov32I) || f.InstAt(zero).imm != 0 {
        return false
    }
    cmp := f.InstAt(d - 1)
    inputs := f.Operands(d - 1)
    if cmp.node != n || inputs.Len() == 0 || inputs[0].vreg != operands[1].vreg {
        return false
    }
    bound := g.Input(n, 1)
    if cmp.op == u16(helios_x64.MopX64.Cmp64) {
        return inputs.Len() == 2 && inputs[1].vreg == bound
    }
    return cmp.op == u16(helios_x64.MopX64.Cmp64I) && inputs.Len() == 1 && int(bound) < g.NodeCount() &&
        g.Op(bound) == helios_ir.Op.ConstWord64 && Cast[u64](i64(Trunc[i32](cmp.imm))) == g.NodeAt(bound).imm
}

// True for the ops whose value is their input's, as an index: copies and the conversions between `Word64` and the
// 32-bit representations (a mask's value is below 2^32, so none of them changes it).
MmaskPreserves(op: helios_ir.Op): bool {
    return match op {
        .Copy | .Word64ToInt32 | .Uint32ToWord64 | .Index32ToWord64 | .Int32ToUint32 | .Uint32ToInt32 { true }
        _ { false }
    }
}

// True when vreg `v`'s value is a mask's (see the file comment), following copies and conversions back from it.
MmaskReaches(f: &helios_ir.MachFunc, g: &helios_ir.Graph, defs: []u32, v0: helios_ir.Vreg): bool {
    var v := v0
    for _ in 0..MmaskMaxHops {
        d := defs[int(v)]
        n := f.VregAt(v).node
        if d == helios_ir.NoMachIndex || n == helios_ir.NoNode || int(n) >= g.NodeCount() {
            return false
        }
        op := g.Op(n)
        if op == helios_ir.Op.CageMask || op == helios_ir.Op.IndexClamp {
            return MmaskIsMaskInst(f, g, defs, d, n)
        }
        if !MmaskPreserves(op) || f.InstAt(d).node != n {
            return false
        }
        // The conversion's source: its instruction's one use.
        var src := helios_ir.NoVreg
        for o in f.Operands(d) {
            if o.kind == helios_ir.OperandKind.Use {
                src = o.vreg
            }
        }
        if src == helios_ir.NoVreg {
            return false
        }
        v = src
    }
    return false
}

// The defining instruction of each vreg of `f`.
MmaskDefs(f: &helios_ir.MachFunc, a: &Arena): layout.CompileError![]u32 from a {
    var defs := a.Slice[u32](f.VregCount()) else { fail helios_ir.LimitError() }
    defs.Fill(helios_ir.NoMachIndex)
    for ii in 0..f.InstCount() {
        for o in f.Operands(Trunc[u32](ii)) {
            if o.kind != helios_ir.OperandKind.Use {
                defs[int(o.vreg)] = Trunc[u32](ii)
            }
        }
    }
    return defs[..]
}

// The defining instruction of one step in this element node's address computation.
MmaskElementDef(f: &helios_ir.MachFunc, defs: []u32, v: helios_ir.Vreg, n: helios_ir.NodeId, op: helios_x64.MopX64): ?u32 {
    i := defs[int(v)]
    if i == helios_ir.NoMachIndex || f.InstAt(i).node != n || f.InstAt(i).op != u16(op) {
        return none
    }
    return some(i)
}

// A base-only memory operand can hide an index in an earlier lea. Follow address copies and check every AddrAdd's
// actual offset operand. A known constant displacement does not read an untrusted index.
MmaskBaseSafe(f: &helios_ir.MachFunc, g: &helios_ir.Graph, defs: []u32, v0: helios_ir.Vreg): bool {
    var v := v0
    for _ in 0..MmaskMaxHops {
        n := f.VregAt(v).node
        if n == helios_ir.NoNode || int(n) >= g.NodeCount() {
            return true
        }
        op := g.Op(n)
        if op != helios_ir.Op.AddrAdd && op != helios_ir.Op.Copy {
            return op != helios_ir.Op.DataAddr
        }
        d := defs[int(v)]
        if d == helios_ir.NoMachIndex || f.InstAt(d).node != n {
            return false
        }
        ins := f.InstAt(d)
        operands := f.Operands(d)
        if op == helios_ir.Op.AddrAdd {
            if ins.op != u16(helios_x64.MopX64.Lea64) || operands.Len() < 2 || g.InputCount(n) != 2 {
                return false
            }
            off := g.Input(n, 1)
            if int(off) >= g.NodeCount() {
                return false
            }
            if operands.Len() == 2 {
                if g.Op(off) != helios_ir.Op.ConstWord64 ||
                    ins.imm != helios_x64.MopDisp(Trunc[i32](g.NodeAt(off).imm), 0) {
                    return false
                }
            } else if operands.Len() != 3 || ins.imm != helios_x64.MopDisp(0, 0) ||
                operands[2].vreg != off || !MmaskReaches(f, g, defs, off) {
                return false
            }
        } else if operands.Len() != 2 {
            return false
        }
        v = operands[1].vreg
    }
    return false
}

// Follow the actual final memory operand to the slot's wrapping add, not just to any masked add in the same node.
MmaskElementAccess(f: &helios_ir.MachFunc, g: &helios_ir.Graph, defs: []u32, i: u32, n: helios_ir.NodeId): bool {
    ops := f.Operands(i)
    if ops.Len() != 2 {
        return false
    }
    var addr := ops[1].vreg
    op := f.InstAt(i).op
    if op == u16(helios_x64.MopX64.MovsdLoad) || op == u16(helios_x64.MopX64.MovsdStore) {
        if f.InstAt(i).imm != helios_x64.MopDisp(Trunc[i32](layout.ElemsHeaderBytes), 0) {
            return false
        }
        decode := MmaskElementDef(f, defs, addr, n, helios_x64.MopX64.DecodeCage) else { return false }
        decoded := f.Operands(decode)
        if decoded.Len() != 2 {
            return false
        }
        addr = decoded[1].vreg
    } else if (op != u16(helios_x64.MopX64.LoadCage64) && op != u16(helios_x64.MopX64.StoreCage64)) ||
        f.InstAt(i).imm != u64(layout.ElemsHeaderBytes) {
        return false
    }
    sum := MmaskElementDef(f, defs, addr, n, helios_x64.MopX64.Add64) else { return false }
    parts := f.Operands(sum)
    if parts.Len() != 3 || parts[2].vreg != g.Input(n, 0) {
        return false
    }
    add := MmaskElementDef(f, defs, parts[1].vreg, n, helios_x64.MopX64.Add32) else { return false }
    added := f.Operands(add)
    x := g.Input(n, 1)
    if added.Len() != 3 || added[2].vreg != x || !MmaskReaches(f, g, defs, x) {
        return false
    }
    start := MmaskElementDef(f, defs, added[1].vreg, n, helios_x64.MopX64.LoadCage32) else { return false }
    start_ops := f.Operands(start)
    return f.InstAt(start).imm == u64(layout.ElemsStart) && start_ops.Len() == 2 && start_ops[1].vreg == parts[2].vreg
}

/// The first unmasked access of `f` (selected from `g`), or none. O(instructions + operands + nodes).
export MmaskCheck(f: &helios_ir.MachFunc, g: &helios_ir.Graph, a: &Arena): layout.CompileError!?MmaskFinding {
    defs := try MmaskDefs(f, a)
    // Per element node: its last selected instruction.
    var last := a.Slice[u32](g.NodeCount()) else { fail helios_ir.LimitError() }
    last.Fill(helios_ir.NoMachIndex)
    for ii in 0..f.InstCount() {
        i := Trunc[u32](ii)
        n := f.InstAt(i).node
        if n != helios_ir.NoNode && int(n) < g.NodeCount() && (g.Op(n) == helios_ir.Op.LoadElement || g.Op(n) == helios_ir.Op.StoreElement) {
            last[int(n)] = i
            continue
        }
        ops := f.Operands(i)
        at := MmaskBaseAt(f.InstAt(i).op)
        if at >= 0 && ops.Len() > at {
            if !MmaskBaseSafe(f, g, defs, ops[at].vreg) {
                return some(MmaskFinding(inst: i, vreg: ops[at].vreg))
            }
            if ops.Len() == at + 2 && !MmaskReaches(f, g, defs, ops[at + 1].vreg) {
                return some(MmaskFinding(inst: i, vreg: ops[at + 1].vreg))
            }
        }
    }
    for k in 0..g.NodeCount() {
        n := Trunc[u32](k)
        if last[k] != helios_ir.NoMachIndex && !MmaskElementAccess(f, g, defs, last[k], n) {
            return some(MmaskFinding(inst: last[k], vreg: g.Input(n, 1)))
        }
    }
    return none
}

/// Runs J35's row and fails with `CompileError.Verify` at the first finding.
export MmaskVerify(f: &helios_ir.MachFunc, g: &helios_ir.Graph, a: &Arena): layout.CompileError!void {
    if (try MmaskCheck(f, g, a)).IsSome() {
        fail layout.CompileError.Verify()
    }
}
