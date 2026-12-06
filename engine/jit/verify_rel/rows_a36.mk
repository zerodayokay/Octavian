// Why: release compiles must guarantee shared-memory loads are never rematerialized, duplicated, or reloaded.
//
// What: A36Row, A36Finding, A36IsSharedLoad, CheckA36, and VerifyA36.
//
// How: scans vregs, live ranges, instructions, and edge moves in linear time to reject Const locations,
// invalid reload homes, or multiple defining machine instructions for any shared-memory load node.

import helios_ir
import layout

/// What an A36 post-allocation finding is about.
export enum A36Row: u8 {
    /// A shared-memory load vreg was marked rematerializable (`konst != NoConst`) or assigned a `Const` location/move.
    RematSharedLoad
    /// A shared-memory load IR node defines a value in more than one machine instruction (duplicated load).
    DuplicateSharedLoad
    /// A shared-memory load vreg has an invalid/non-slot/non-register location or reload move.
    NonSlotReload
}

/// One A36 post-allocation finding.
export struct A36Finding {
    /// The A36 rule violated.
    export row: A36Row
    /// The offending machine instruction, or `helios_ir.NoMachIndex` when vreg/range-level.
    export inst: u32
    /// The shared-load virtual register, or `helios_ir.NoVreg`.
    export vreg: helios_ir.Vreg
    /// The shared-load IR node, or `helios_ir.NoNode`.
    export node: helios_ir.NodeId
}

/// True when IR node `n` in `g` is a shared-memory load subject to A36 (`LoadTypedArray`, `VecLoad`, or carrying
/// `LoadSharedMem`).
export A36IsSharedLoad(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || g.IsDead(n) {
        return false
    }
    nd := g.NodeAt(n)
    return nd.op == helios_ir.Op.LoadTypedArray || nd.op == helios_ir.Op.VecLoad || (nd.flags & helios_ir.LoadSharedMem) != 0
}

// True when `loc` is a valid non-rematerialized storage location (register or valid frame spill/closure slot).
A36ValidHome(alloc: &helios_ir.MachAlloc, loc: helios_ir.Location): bool {
    return match loc.kind {
        .Gpr { loc.reg < 16 }
        .Xmm { loc.reg < 16 }
        .Slot { loc.at == helios_ir.SlotClosure || AllocIsSpill(alloc, loc.at) }
        _ { false }
    }
}

/// First A36 finding over `(g, f, alloc)`, or none when clean.
export CheckA36(g: &helios_ir.Graph, f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, a: &Arena): layout.CompileError!?A36Finding {
    nn := g.NodeCount()
    nv := f.VregCount()
    var def_count := a.Slice[u32](nn) else { fail AllocOom() }
    def_count.Fill(0)
    var is_shared_vreg := a.Slice[bool](nv) else { fail AllocOom() }
    is_shared_vreg.Fill(false)

    // 1. Identify every vreg originating from a shared-memory load IR node and check no rematerialization (`konst`).
    for vi in 0..nv {
        v := Trunc[u32](vi)
        vr := f.VregAt(v)
        if !A36IsSharedLoad(g, vr.node) {
            continue
        }
        is_shared_vreg[vi] = true
        if vr.konst != helios_ir.NoConst {
            return some(A36Finding(row: A36Row.RematSharedLoad, inst: helios_ir.NoMachIndex, vreg: v, node: vr.node))
        }
        // Check all live ranges of this shared-load vreg: never Const, always valid reg or frame spill slot.
        for r in alloc.RangesOf(v) {
            if r.loc.kind == helios_ir.LocKind.Const {
                return some(A36Finding(row: A36Row.RematSharedLoad, inst: helios_ir.NoMachIndex, vreg: v, node: vr.node))
            }
            if !A36ValidHome(alloc, r.loc) {
                return some(A36Finding(row: A36Row.NonSlotReload, inst: helios_ir.NoMachIndex, vreg: v, node: vr.node))
            }
            // If a range starts at a program point `p`, any move into `r.loc` at `p` must copy from reg/slot, never Const.
            if int(r.from) < f.InstCount() * 2 {
                for m in alloc.MovesAt(r.from) {
                    if m.dst.Same(r.loc) {
                        if m.src.kind == helios_ir.LocKind.Const {
                            return some(A36Finding(row: A36Row.RematSharedLoad, inst: r.from / 2, vreg: v, node: vr.node))
                        }
                        if !A36ValidHome(alloc, m.src) {
                            return some(A36Finding(row: A36Row.NonSlotReload, inst: r.from / 2, vreg: v, node: vr.node))
                        }
                    }
                }
            }
        }
    }

    // 2. Walk every instruction of `f`: each shared-load IR node may define a vreg in at most ONE instruction
    //    (catching duplicated loads), and every operand referencing a shared-load vreg must hold a valid reg/slot.
    for ii in 0..f.InstCount() {
        i := Trunc[u32](ii)
        ops := f.Operands(i)
        var inst_def_node := helios_ir.NoNode
        for k, o in ops {
            if int(o.vreg) >= nv || !is_shared_vreg[int(o.vreg)] {
                continue
            }
            node := f.VregAt(o.vreg).node
            loc := alloc.OperandLoc(f, i, k)
            if loc.kind == helios_ir.LocKind.Const {
                return some(A36Finding(row: A36Row.RematSharedLoad, inst: i, vreg: o.vreg, node: node))
            }
            if !A36ValidHome(alloc, loc) {
                return some(A36Finding(row: A36Row.NonSlotReload, inst: i, vreg: o.vreg, node: node))
            }
            if o.kind != helios_ir.OperandKind.Use && inst_def_node != node {
                inst_def_node = node
                def_count[int(node)] += 1
                if def_count[int(node)] > 1 {
                    return some(A36Finding(row: A36Row.DuplicateSharedLoad, inst: i, vreg: o.vreg, node: node))
                }
            }
        }
    }

    // 3. Check edge moves: if a shared-load vreg is passed into a block parameter at block entry, no edge move
    //    filling its entry location may materialize it from `LocKind.Const`.
    for ei in 0..f.EdgeCount() {
        e := Trunc[u32](ei)
        ed := f.EdgeAt(e)
        args := f.EdgeArgs(e)
        params := f.Params(ed.to)
        t_first := f.BlockAt(ed.to).insts_at * 2
        for k in 0..args.Len() {
            av := args[k]
            if int(av) >= nv || !is_shared_vreg[int(av)] {
                continue
            }
            if k >= params.Len() {
                continue
            }
            pv := params[k]
            dst_loc := alloc.LocationAt(pv, t_first)
            if dst_loc.kind == helios_ir.LocKind.None {
                continue
            }
            for m in alloc.EdgeMoves(e) {
                if m.dst.Same(dst_loc) && m.src.kind == helios_ir.LocKind.Const {
                    return some(A36Finding(row: A36Row.RematSharedLoad, inst: helios_ir.NoMachIndex, vreg: av, node: f.VregAt(av).node))
                }
            }
        }
    }
    return none
}

/// Runs A36's post-allocation check and fails with `CompileError.Verify` on any violation.
export VerifyA36(g: &helios_ir.Graph, f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, a: &Arena): layout.CompileError!void {
    if (try CheckA36(g, f, alloc, a)).IsSome() {
        fail layout.CompileError.Verify()
    }
}
