// Why: Implements `SwitchInt`, `SwitchStr`, and `SwitchCompletion` fallbacks over verified Lumen switch tables.
// What: `SwitchIntKey`, `Rt.GenericSwitchInt`, `Rt.GenericSwitchStr`, and `Rt.GenericSwitchCompletion`.
// How: Decodes the instruction's constant index, looks up the target PC in the verified image's switch table via `runtime.RayRt.SwitchTarget`, and rethrows throw completions or exits via `NeedsEnv()` on non-atom strings.

import oct_base.bits
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.roots
import oct_heap.stack
import oct_heap.word
import runtime

struct Pick {
    target: u32
    matched: bool
}

// The decoded switch instruction at `pc` of `code` when its op is `op`; none on a corrupt frame.
SwitchIns(code: []u8, pc: u32, op: ops.Op): ?lumen.DecodedInstr {
    ins := lumen.DecodeInstruction(code, pc) else {
        return none
    }
    if ins.op != op {
        return none
    }
    return some(ins)
}

// What switch table constant `k` of the frame at `fp` answers for `key` (none: no case can match, so the default);
// none for a Heap with no code table, a frame naming no verified code or a constant that is no switch table.
PickIn(h: &roots.Heap, vs: &stack.VmStack, fp: u64, k: u32, key: ?u32): ?Pick {
    ct := h.Code() else {
        return none
    }
    img := runtime.FrameImage(ct, vs, fp) else {
        return none
    }
    bytes := img.Bytes()
    d := runtime.SwitchDefault(bytes, k) else {
        return none
    }
    if want := key {
        if t := runtime.SwitchFind(bytes, k, want) {
            return some(Pick(target: t, matched: true))
        }
    }
    return some(Pick(target: d, matched: false))
}

// ECMA-262 14.12.3 CaseClauseIsSelected (sec-runtime-semantics-caseclauseisselected)
/// Step 4, IsStrictlyEqual(input, clauseSelector), with int32 selectors (7.2.14 step 2, Number::equal, 6.1.6.1.13):
/// only a Number selects one, and only the int32 it equals, -0 the selector 0. The key bits of that int32, or none
/// when no int32 selector can be selected (a non-Number, NaN, a fraction, a value outside the int32 range).
export SwitchIntKey(v: word.Value): ?u32 {
    if word.IsInt32(v) {
        return some(bits.I32Bits(word.UnboxInt32(v)))
    }
    if !word.IsDouble(v) {
        return none
    }
    d := word.UnboxDouble(v)
    i := bits.ClampF64ToI32(d)
    // NaN equals nothing, and a clamped or truncated value differs from `d`.
    if Cast[f64](i) != d {
        return none
    }
    return some(bits.I32Bits(i))
}

// ECMA-262 14.12.2 CaseBlockEvaluation (sec-runtime-semantics-caseblockevaluation)
// Over a table Lumen builds when
// every case selector is a distinct int32 literal (oct_front.lumen's gen_loop.mk SwitchTable): the selectors are
// literals, so evaluating them (step 3.a.i's CaseClauseIsSelected step 2) has no effect, and the first clause whose
// selector `input` strictly equals is the first case with its key (Lumen keeps a repeated key's first case).
/// SwitchInt's fallback (frame form): the selected case's target, else the default's (the `default` clause, or the
/// end of the switch).
export Rt.GenericSwitchInt(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    ins := SwitchIns(code, pc, ops.Op.SwitchInt) else {
        return runtime.InternalError(mut *h)
    }
    // 14.12.2 step 1 (input is the discriminant register's value), then CaseClauseIsSelected for each clause in order.
    key := SwitchIntKey(vs.ReadReg(fp, Trunc[u32](ins.operands[0].val)))
    p := PickIn(&*h, &*vs, fp, Trunc[u32](ins.operands[1].val), key) else {
        return runtime.InternalError(mut *h)
    }
    return u64(p.target)
}

// ECMA-262 14.12.2 CaseBlockEvaluation (sec-runtime-semantics-caseblockevaluation)
// Over a table whose selectors are
// String literals, each an agent atom.
/// SwitchStr's fallback (frame form): a non-String selects no case (IsStrictlyEqual, 7.2.14 step 1: different types),
/// so the default; a String that is a case's own atom selects that case; any other String may still equal a case by
/// its code units, which the environment compares (runtime/env_cells.mk's SwitchStrAt).
export Rt.GenericSwitchStr(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    ins := SwitchIns(code, pc, ops.Op.SwitchStr) else {
        return runtime.InternalError(mut *h)
    }
    s := vs.ReadReg(fp, Trunc[u32](ins.operands[0].val))
    // An atom's String is its cell, so the cell's index is the key an identical String has.
    key: ?u32 = if word.IsString(s) { some(word.RefIndex(s)) } else { none }
    p := PickIn(&*h, &*vs, fp, Trunc[u32](ins.operands[1].val), key) else {
        return runtime.InternalError(mut *h)
    }
    if p.matched || key.IsNone() {
        return u64(p.target)
    }
    return NeedsEnv()
}

// ECMA-262 14.15.3 Evaluation (sec-try-statement-runtime-semantics-evaluation)
// ECMA-262 14.15.3 Evaluation (sec-try-statement-runtime-semantics-evaluation)
// `finally` completion handling (step 3: when the Finally completes normally, the completion is the Block's): the completion (`kind`, `val`) Lumen
// kept in two registers (gen_try.mk's TryFinally) goes on as it was interrupted.
/// SwitchCompletion's fallback (frame form): a throw puts `val` back in `cx.pending` and raises EXC; a jump route
/// (kind CompletionJumpBase + i) goes to its case's target; a normal completion (no case) to the default, past the
/// `try`.
export Rt.GenericSwitchCompletion(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    ins := SwitchIns(code, pc, ops.Op.SwitchCompletion) else {
        return runtime.InternalError(mut *h)
    }
    kind := vs.ReadReg(fp, Trunc[u32](ins.operands[0].val))
    // Lumen writes `kind` with LdInt or GetPending only, so anything else is a corrupt frame.
    if !word.IsInt32(kind) {
        return runtime.InternalError(mut *h)
    }
    k := word.UnboxInt32(kind)
    // A throw completion: C is the Block's throw, rethrown from here so the handlers outside the `try` see it.
    if k == lumen.CompletionThrow {
        h.CxMut().pending = vs.ReadReg(fp, Trunc[u32](ins.operands[1].val))
        return word.Exc
    }
    p := PickIn(&*h, &*vs, fp, Trunc[u32](ins.operands[2].val), some(bits.I32Bits(k))) else {
        return runtime.InternalError(mut *h)
    }
    return u64(p.target)
}
