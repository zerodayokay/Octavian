// Why: Lowers monomorphic calls to `fast_ok` bound host functions directly to `Op.CallFast` without argument arrays or handle scopes.
// What: `LowHostEntryBit`, `LowIsHostEntry`, and internal `LowHostCall`.
// How: Guards the callee closure with `CheckFunction` and `CheckSameRealm` (respecting ledger retirements), requires exact arity and value-word parameters, marks non-collecting/non-script flags on `CallFast`, and tags the host-table index with `LowHostEntryBit`.

import helios_ir
import layout
import oct_front.lumen

/// The bit of a `CallFast` immediate that marks a host fast entry (06 B1), the rest being its host-table index; owned
/// by `helios_ir`, whose Mach lift recognises host entries below this layer.
export const LowHostEntryBit: u64 = helios_ir.MachHostEntryBit

/// True when `CallFast` node immediate `imm` names a host fast entry; its host-table index is then the low word.
export LowIsHostEntry(imm: u64): bool {
    return (imm & LowHostEntryBit) != 0
}

// Lowers `Call d, fn, this, args, f` (spectrum/ops' row) to a host fast call when it qualifies; false leaves the
// bytecode to the rest of the lowering.
LowHostCall[S: LowSource](st: mut LowState, src: &S, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!bool {
    if ins.operand_count != 5 {
        return false
    }
    prof := b.input.Profile(Trunc[u32](ins.operands[4].val))
    if prof.ntargets != 1 {
        return false
    }
    h := src.HostFast(prof.targets[0]) else { return false }
    run := ins.operands[3]
    // The fast entry takes exactly its arity (12 5.6's `argc` = A); a function that may collect or run script has
    // no fast entry (06 B1's `fast_ok`); entries requiring per-argument tag guards must route through `LowEmitCallOp`;
    // and J23: a held guard kind leaves the call generic.
    if !h.values || run.count != u32(h.arity) || h.arg_guards != 0 || (h.flags & (helios_ir.CallMayCollect | helios_ir.CallMayRunScript)) != 0 {
        return false
    }
    if b.SiteHolds(helios_ir.CheckKind.Function) || b.SiteHolds(helios_ir.CheckKind.SameRealm) {
        return false
    }
    callee := try b.Reg(int(ins.operands[1].val))
    this := try b.Reg(int(ins.operands[2].val))
    cells := LowNoCells(unused: 0)
    fs := SpecGuard(helios_ir.CheckKind.Function, helios_ir.Op.CheckFunction, callee, u64(prof.targets[0]))
    _ = try b.Speculate(g, &cells, &fs)
    rs := SpecGuard(helios_ir.CheckKind.SameRealm, helios_ir.Op.CheckSameRealm, callee, 0)
    _ = try b.Speculate(g, &cells, &rs)
    st.args.Clear()
    st.args.Push(callee) else { fail LowOom() }
    st.args.Push(this) else { fail LowOom() }
    for r in int(run.val)..int(run.val) + int(run.count) {
        st.args.Push(try b.Reg(r)) else { fail LowOom() }
    }
    dest := Trunc[u32](ins.operands[0].val)
    c := try b.Call(g, helios_ir.Op.CallFast, LowHostEntryBit | u64(h.entry), st.args.Items(), h.flags, dest)
    try b.SetReg(int(dest), c)
    return true
}
