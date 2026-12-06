// Why: Implements `Rt` fallbacks for `LdCallee`, `LdNewTarget`, TDZ-checked local cells, global lexical init, `eval`, `delete` global, and `with` base objects.
// What: `LoadCallee`, `TdzChecked`, `Rt.GenericLdCallee`, `Rt.GenericLdLocalCellChecked`, `Rt.GenericStLocalCellChecked`, `Rt.GenericInitGlobalLexical`, `LoadNewTarget`, `Rt.GenericLdNewTarget`, `Rt.GenericCallEval`, `Rt.GenericCallEvalSpread`, `Rt.GenericDeleteGlobal`, `Rt.GenericSetProtoLiteral`, and `Rt.GenericWithBaseObject`.
// How: Decodes frame-cell destinations (`LoadCallee`, `LoadNewTarget`) directly via `lumen.DecodeInstruction` and exits via `NeedsEnv()` for `Env`-dependent scope operations.

import oct_front.lumen
import oct_heap.roots
import oct_heap.stack
import oct_heap.word
import oct_object.closure
import runtime

/// LdCallee's fallback body (frame form, its Row sets `frame_cells`): writes the running function object, frame cell
/// 5, to the instruction's register `d` and answers the next pc. A named function expression's own name reads
/// it (ECMA-262 15.2.5 step 3: the name is bound to the closure itself). None when no one-operand instruction decodes
/// at `pc`: the verifier passed the code, so only a corrupt frame gives that, and the caller fails it.
export LoadCallee(vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): ?u64 {
    ins := lumen.DecodeInstruction(code, pc) else {
        return none
    }
    if ins.operand_count != 1 {
        return none
    }
    vs.WriteReg(fp, Trunc[u32](ins.operands[0].val), vs.ReadFrameCell(fp, stack.CellCallee))
    return some(u64(pc +% ins.len))
}

/// The TDZ check of a binding's stored value `v`: `v` itself, or EXC with a ReferenceError
/// pending while it is the TDZ special, which therefore never reaches a JavaScript-visible place. The checked
/// local-cell fallbacks run it on the value they read.
/// OCT: cell reads wait for direct object-heap access from `roots.Heap`.
export TdzChecked(h: mut roots.Heap, v: word.Value): word.Value {
    if closure.IsTdz(v) {
        return runtime.ThrowReferenceError(mut *h, "binding accessed before initialization")
    }
    return v
}

/// LdCallee's fallback (frame form): LoadCallee, or an internal error on a corrupt frame.
export Rt.GenericLdCallee(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    next := LoadCallee(mut *vs, fp, pc, code) else {
        return runtime.InternalError(mut *h)
    }
    return next
}

/// LdLocalCellChecked's fallback (value form): the value of local cell `c`, or a ReferenceError in its TDZ.
/// OCT: stub until the object heap is reachable from an Rt fallback: then
/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericLdLocalCellChecked(h: mut roots.Heap, c: word.Value): word.Value {
    _ = h
    return NeedsEnv()
}

/// StLocalCellChecked's fallback (value form): stores `v` into local cell `c`, or a ReferenceError in its TDZ.
/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericStLocalCellChecked(h: mut roots.Heap, c: word.Value, v: word.Value): word.Value {
    _ = h
    return NeedsEnv()
}

/// InitGlobalLexical's fallback (value form): initializes script-scope binding `k` to `v` (16.1.7 step 15.b).
/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericInitGlobalLexical(h: mut roots.Heap, k: u32, v: word.Value): word.Value {
    _ = h
    return NeedsEnv()
}

/// LdNewTarget's fallback body (frame form, its Row sets `frame_cells`): writes `new.target` from frame cell 6
/// (`stack.CellNewTarget`) to register `d` and answers the next pc (ECMA-262 13.3.12.1).
export LoadNewTarget(vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): ?u64 {
    ins := lumen.DecodeInstruction(code, pc) else {
        return none
    }
    if ins.operand_count != 1 {
        return none
    }
    vs.WriteReg(fp, Trunc[u32](ins.operands[0].val), vs.ReadFrameCell(fp, stack.CellNewTarget))
    return some(u64(pc +% ins.len))
}

/// LdNewTarget's fallback (frame form): LoadNewTarget, or an internal error on a corrupt frame.
export Rt.GenericLdNewTarget(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    next := LoadNewTarget(mut *vs, fp, pc, code) else {
        return runtime.InternalError(mut *h)
    }
    return next
}

/// CallEval's fallback (frame form): direct `eval(...)` performed by the environment (`runtime/drive.mk`).
export Rt.GenericCallEval(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// CallEvalSpread's fallback (frame form): direct `eval(...args)` performed by the environment (`runtime/drive.mk`).
export Rt.GenericCallEvalSpread(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// DeleteGlobal's fallback (frame form): deletes a global binding (`delete ident`, ECMA-262 13.5.1.2).
export Rt.GenericDeleteGlobal(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// SetProtoLiteral's fallback (value form): sets object literal [[Prototype]] (`{ __proto__: v }`, ECMA-262 B.3.1).
export Rt.GenericSetProtoLiteral(h: mut roots.Heap, o: word.Value, v: word.Value): word.Value {
    _ = h
    _ = o
    _ = v
    return NeedsEnv()
}

/// WithBaseObject's fallback (frame form): resolves identifier through DynEnv and writes `(fn, this)` (ECMA-262 13.3.6.1).
export Rt.GenericWithBaseObject(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}
