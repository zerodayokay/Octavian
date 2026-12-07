// Helios x86-64 instruction selection for single-block polymorphic (`LoadPropPoly`) and megamorphic
// (`LoadPropMega`) property loads . Kept modular so `isel_pat_mem.mk` needs only a 1-line dispatch hook.

import helios_ir
import layout

// Selects `Op.LoadPropPoly` or `Op.LoadPropMega` into its macro opcode carrying all lifted operands (obj/recv,
// def result, and eager frame-state + Remat leaf uses) at their allocated locations.
IselLoadProp(st: mut IselSel, op: helios_ir.Op): layout.CompileError!void {
    mop := match op {
        .LoadPropPoly { MopX64.LoadPropPoly }
        .LoadPropMega { MopX64.LoadPropMega }
        _ { fail layout.CompileError.Internal() }
    }
    try IselMacro(st, mop, st.g.NodeAt(st.node).imm)
}
