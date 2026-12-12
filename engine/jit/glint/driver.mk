// Why: Implements the Glint compile driver loop, exception handler trampolines, OSR loop discovery, switch dispatch, and default JS call lowering.
// What: `DrvBytecodeLimit`, `DrvLabels`, `DrvBuildHandlers`, `DrvSentinelFor`, `DrvCollectLoopTargets`, `DefaultGlintCallLookup`, `DrvEmitSwitch`, `DrvEmit`, and `DrvPcPairs`.
// How: Enforces the 1 MiB bytecode limit without panicking, maps masm faults to `layout.CompileError`, optionally inlines Int32/Double `LdConst` immediates, and routes driver-owned control/call opcodes separately from generated emitters.

import layout
import oct_base.bits
import builtin_table = oct_exec.builtins.table
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.cage
import oct_object.realm
import oct_object.string
import masm

// Per-function bytecode size limit (1 MiB) for in-agent Glint compiles.
const DrvBytecodeLimit: int = 1 << 20
const SwitchEntryBytes: int = 9

DrvLimit(): layout.CompileError {
    return layout.CompileError(kind: layout.CompileErrorKind.Limit)
}

DrvUnsupported(): layout.CompileError {
    return layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
}

struct DrvHandlerTrampoline {
    handler_pc: u32
    stub_label: masm.Label
    target_label: masm.Label
}

// The verifier has no public jump-target and loop-header bitmaps. Index every instruction boundary by
// bytecode pc so operands can name forward targets in O(1), and keep the labels for final pc-pair offsets.
DrvLabels(a: &Arena, g: mut masm.Glint, bc: []u8): layout.CompileError!List[?masm.Label] from a {
    var labels := List[?masm.Label].New(a)
    labels.Resize(bc.Len(), none) else { fail DrvLimit() }
    var pc: u32 = 0
    for int(pc) < bc.Len() {
        instr := lumen.DecodeInstruction(bc, pc) else { fail layout.CompileError.Verify() }
        labels.ItemsMut()[int(pc)] = some(g.NewLabel())
        pc += instr.len
    }
    try DrvEmissionError(g.Failure())
    return labels
}

// Builds one trampoline label per distinct exception handler target (`TERM` exits, `EXC` jumps to handler).
DrvBuildHandlers(
    a: &Arena,
    g: mut masm.Glint,
    handlers: []lumen.ExceptionHandler,
    labels: []?masm.Label,
): layout.CompileError!List[DrvHandlerTrampoline] from a {
    var out := List[DrvHandlerTrampoline].New(a)
    for h in handlers {
        if Cast[int](h.handler_pc) >= labels.Len() {
            fail layout.CompileError.Verify()
        }
        tgt := labels[Cast[int](h.handler_pc)] else { fail layout.CompileError.Verify() }
        var exists := false
        for prev in out.Items() {
            if prev.handler_pc == h.handler_pc {
                exists = true
                break
            }
        }
        if !exists {
            out.Push(DrvHandlerTrampoline(
                handler_pc: h.handler_pc,
                stub_label: g.NewLabel(),
                target_label: tgt,
            )) else { fail DrvLimit() }
        }
    }
    try DrvEmissionError(g.Failure())
    return out
}

// Resolves the sentinel jump target for bytecode `pc`: the innermost covering handler's trampoline,
// or the frame's exit label when unguarded.
DrvSentinelFor(
    pc: u32,
    handlers: []lumen.ExceptionHandler,
    tramps: []DrvHandlerTrampoline,
    exit_lbl: masm.Label,
): masm.Label {
    var best_span: u32 = 0xFFFF_FFFF
    var best_pc: u32 = 0
    var found := false
    for h in handlers {
        if pc >= h.start_pc && pc < h.end_pc {
            span := h.end_pc -% h.start_pc
            if !found || span < best_span {
                best_span = span
                best_pc = h.handler_pc
                found = true
            }
        }
    }
    if !found {
        return exit_lbl
    }
    for t in tramps {
        if t.handler_pc == best_pc {
            return t.stub_label
        }
    }
    return exit_lbl
}

// Collects unique backward loop-header targets for OSR entry dispatch.
DrvCollectLoopTargets(
    a: &Arena,
    bc: []u8,
    labels: []?masm.Label,
): layout.CompileError!(pcs: List[u32], lbls: List[masm.Label]) from a {
    var pcs := List[u32].New(a)
    var lbls := List[masm.Label].New(a)
    var pc: u32 = 0
    for int(pc) < bc.Len() {
        instr := lumen.DecodeInstruction(bc, pc) else { fail layout.CompileError.Verify() }
        if instr.op == ops.Op.Loop && instr.operand_count >= 1 {
            tgt_i := i64(instr.pc) + instr.operands[0].val
            if tgt_i >= 0 && tgt_i < i64(labels.Len()) {
                tgt_pc := Trunc[u32](tgt_i)
                if lbl := labels[Cast[int](tgt_pc)] {
                    var seen := false
                    for prev in pcs.Items() {
                        if prev == tgt_pc {
                            seen = true
                            break
                        }
                    }
                    if !seen {
                        pcs.Push(tgt_pc) else { fail DrvLimit() }
                        lbls.Push(lbl) else { fail DrvLimit() }
                    }
                }
            }
        }
        pc += instr.len
    }
    return (pcs: pcs, lbls: lbls)
}

DrvEmissionError(fault: masm.Fault): layout.CompileError!void {
    if fault == masm.Fault.OutOfMemory {
        fail DrvLimit()
    }
    if fault != masm.Fault.None {
        fail layout.CompileError.Internal()
    }
}

/// Default Glint call-family lowering (`Call`, `CallUndefThis`, `CallSpread`, `New`, `NewSpread`, `SuperCall`, `SuperCallSpread`).
export DefaultGlintCallLookup(op: ops.Op): ?GlintEmitter {
    return match op {
        .Call { some(DrvEmitCallDirect) }
        .CallUndefThis { some(DrvEmitCallUndefThisDirect) }
        .CallSpread | .New | .NewSpread | .SuperCall | .SuperCallSpread { some(DrvEmitCallGeneric) }
        _ { none }
    }
}

// A caller may tier up before its first string lookup. Derive candidate
// names from the installer at build time instead of relying on feedback
// being present. The machine code always checks the live IC and holder.
const StringProtoNames: []str = CollectStringProtoNames(EvalArena()).Must() fuel 2_000_000

CollectStringProtoNames(a: &Arena): OutOfMemory![]str from a {
    var names := List[str].New(a)
    for row in builtin_table.Props {
        if row.holder != realm.IntrinsicId.StringProto { continue }
        if name := row.prop.key.NameStr() {
            if name != "constructor" && name != "length" { try names.Push(name) }
        }
    }
    return names.Done()[..]
}

// Tracking a single method register avoids emitting a builtin check at
// unrelated calls. Control flow and argument evaluation may replace the
// register or prototype, so the call must still guard the actual callee.
DrvStringHints(record: &lumen.CodeRecord, op: ops.Op, operands: mut masm.Operands, live: &GlintLiveConstants, method_cell: i32): i32 {
    if op == ops.Op.GetNamed || op == ops.Op.GetNamedOpt {
        key := Trunc[u32](operands.imm[2])
        ent := record.consts.Get(key) else { return method_cell }
        if ent.tag == lumen.ConstTag.Atom && ent.u32_a != 0 && ent.u32_a == live.length_atom {
            operands.string_length = true
        } else if name := record.consts.AtomStr(key) {
            for candidate in StringProtoNames {
                if name != candidate { continue }
                operands.string_method = true
                if name == "charCodeAt" { return operands.cell[0] }
                break
            }
        }
    } else if op == ops.Op.Call && method_cell != 0 && operands.cell[1] == method_cell {
        operands.char_code_at = live.char_code_at
        return 0
    }
    return method_cell
}

DrvOwnHint(op: ops.Op, operands: mut masm.Operands, sites: []OwnCall) {
    slot := operands.ic_site else { return }
    argc := if op == ops.Op.Call { operands.imm[3] } else { operands.imm[2] }
    for site in sites {
        if site.slot != slot { continue }
        if (site.method && op == ops.Op.Call && argc == 1) || (!site.method && argc == 2) {
            operands.has_own = site.index
        }
        return
    }
}

DrvEmitCallDirect(g: mut masm.Glint, op: masm.Operands) {
    g.EmitGlintCallDirect(u16(ops.OpCode(ops.Op.Call)), &op, op.cell[0], op.cell[1], some(op.cell[2]), op.cell[3], Cast[int](op.imm[3]))
}

DrvEmitCallUndefThisDirect(g: mut masm.Glint, op: masm.Operands) {
    g.EmitGlintCallDirect(u16(ops.OpCode(ops.Op.CallUndefThis)), &op, op.cell[0], op.cell[1], none, op.cell[2], Cast[int](op.imm[2]))
}

DrvEmitCallGeneric(g: mut masm.Glint, op: masm.Operands) {
    // Generic fallback decodes actual opcode from bytecode at `op.pc`.
    _ = g.CallGeneric(u16(ops.OpCode(ops.Op.Call)), &op)
}

DrvEmitSwitch(
    a: &Arena,
    g: mut masm.Glint,
    record: &lumen.CodeRecord,
    op: ops.Op,
    operands: masm.Operands,
    labels: []?masm.Label,
): layout.CompileError!void {
    const_idx := if op == ops.Op.SwitchCompletion { Cast[int](operands.imm[2]) } else { Cast[int](operands.imm[1]) }
    if const_idx < 0 || const_idx >= record.consts.entries.Len() {
        fail layout.CompileError.Verify()
    }
    entry := record.consts.entries.Items()[const_idx]
    if entry.tag != lumen.ConstTag.SwitchTable {
        fail layout.CompileError.Verify()
    }
    var pcs := List[u32].New(a)
    var lbls := List[masm.Label].New(a)
    def_pc := entry.u32_a
    if Cast[int](def_pc) < labels.Len() {
        if lbl := labels[Cast[int](def_pc)] {
            pcs.Push(def_pc) else { fail DrvLimit() }
            lbls.Push(lbl) else { fail DrvLimit() }
        }
    }
    blob := record.consts.blob.Items()
    boff := Cast[int](entry.blob_off)
    blen := Cast[int](entry.blob_len)
    if boff >= 0 && blen >= 0 && boff + blen <= blob.Len() {
        slice := blob[boff..boff + blen]
        var at := 0
        for at + SwitchEntryBytes <= slice.Len() {
            if tgt := bits.ReadU32LE(slice, at + 5) {
                if Cast[int](tgt) < labels.Len() {
                    if lbl := labels[Cast[int](tgt)] {
                        var seen := false
                        for p in pcs.Items() {
                            if p == tgt {
                                seen = true
                                break
                            }
                        }
                        if !seen {
                            pcs.Push(tgt) else { fail DrvLimit() }
                            lbls.Push(lbl) else { fail DrvLimit() }
                        }
                    }
                }
            }
            at += SwitchEntryBytes
        }
    }
    g.EmitSwitchGeneric(u16(ops.OpCode(op)), &operands, pcs.Items(), lbls.Items())
}

DrvEmit(
    a: &Arena,
    g: mut masm.Glint,
    record: &lumen.CodeRecord,
    input: &GlintCompileInput,
    instr: &lumen.DecodedInstr,
    operands: masm.Operands,
    labels: []?masm.Label,
    emitters: GlintLookup,
    calls: ?GlintLookup,
    inline_consts: bool,
    live: ?GlintLiveConstants,
): layout.CompileError!void {
    op := instr.op
    match op {
        .Jmp { g.Jmp(operands.target[0]) }
        .Return { g.ReturnGlintCell(operands.cell[0]) }
        .Loop {
            off := Trunc[i32](instr.operands[0].val)
            weight := 1 +% Trunc[i32]((u32(0) -% Trunc[u32](off)) >> 4)
            g.EmitGlintLoop(input.function_index, operands.pc, weight, operands.target[0], operands.sentinel)
        }
        .SwitchInt | .SwitchStr | .SwitchCompletion {
            try DrvEmitSwitch(a, g, record, op, operands, labels)
        }
        .LdConst {
            if inline_consts {
                k := Cast[int](operands.imm[1])
                if k >= 0 && k < record.consts.entries.Len() {
                    ent := record.consts.entries.Items()[k]
                    if ent.tag == lumen.ConstTag.Atom && ent.u32_a != 0 && ent.u32_a != lumen.ImageNoAtom {
                        if constants := live {
                            cl := constants.cells
                            // T14: only an interned, pinned, public string can
                            // be named by a relocation in shared code.
                            atom := ent.u32_a
                            required := cage.GcPublic | cage.GcPinned
                            if (cl.Gc(atom) & required) == required && (cl.Flags(atom) & string.FlagAtom) != 0 {
                                g.StoreAtomCell(operands.cell[0], atom)
                                try DrvEmissionError(g.Failure())
                                return
                            }
                        }
                    }
                    if ent.tag == lumen.ConstTag.Int32 {
                        g.StoreInt32ImmCell(operands.cell[0], ent.i32_val)
                        try DrvEmissionError(g.Failure())
                        return
                    }
                    if ent.tag == lumen.ConstTag.Double {
                        g.LoadConst(masm.Gpr.Rax, ent.u64_val)
                        dst := operands.cell[0]
                        g.StoreCell(dst, masm.Gpr.Rax)
                        try DrvEmissionError(g.Failure())
                        return
                    }
                }
            }
            emit := emitters(op) else { fail DrvUnsupported() }
            emit(g, operands)
        }
        _ {
            lookup := if GlintDriverOpcode(op) {
                calls else { fail DrvUnsupported() }
            } else {
                emitters
            }
            emit := lookup(op) else { fail DrvUnsupported() }
            emit(g, operands)
        }
    }
    try DrvEmissionError(g.Failure())
}

DrvPcPairs(a: &Arena, g: &masm.Glint, labels: []?masm.Label): layout.CompileError!List[GlintPcPair] from a {
    var pairs := List[GlintPcPair].New(a)
    for pc in 0..labels.Len() {
        if label := labels[pc] {
            offset := g.LabelOffset(label) else { fail layout.CompileError.Internal() }
            pairs.Push(GlintPcPair(bytecode_pc: Trunc[u32](pc), code_pc: Trunc[u32](offset))) else { fail DrvLimit() }
        }
    }
    return pairs
}
