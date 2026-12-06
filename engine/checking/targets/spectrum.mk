// Why: arithmetic and comparison Ray arms need differential fuzzing against fallback abstract operations.
// What: LatticeSize, SpectrumEnd, SpectrumCovId, CompareOutcome, FuzzSpectrum, FuzzSpectrumHits, SpectrumRun, and RunSpectrum.
// How: maps three-byte fuzz inputs to an op and two 19-class lattice operands, then compares Ray execution against RunFrameFallbackOnly.

import dispatch
import oct_exec.ray
import oct_exec.rt
import oct_exec.runtime
import oct_front.lumen
import oct_front.lumen.verify
import oct_front.spectrum.ops
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import std.mem

// OCT: while `Rt.Generic*` binary ops answer the Fallback word, such runs are counted as
// not comparable rather than agreement.

// The binary operations the target runs: arith and compare groups (defs/arith, defs/compare).
const SpectrumOps: [20]ops.Op = [
    ops.Op.Add, ops.Op.Sub, ops.Op.Mul, ops.Op.Div, ops.Op.Mod, ops.Op.Exp,
    ops.Op.BitAnd, ops.Op.BitOr, ops.Op.BitXor, ops.Op.Shl, ops.Op.Sar, ops.Op.Shr,
    ops.Op.Eq, ops.Op.StrictEq, ops.Op.Ne, ops.Op.StrictNe, ops.Op.Lt, ops.Op.Le, ops.Op.Gt, ops.Op.Ge,
]

/// How many lattice classes an operand byte picks from (the immediate and number classes).
export const LatticeSize: int = 19

/// How one run of `spectrum` ended.
export enum SpectrumEnd {
    /// Ray's arm and the fallback gave the same value, or both threw.
    Agree
    /// The fallback returned the stub Fallback word, so nothing was compared.
    NotComparable
    /// They differ: a finding.
    Mismatch
}

/// The coverage id of one run: its operation and how it ended, so the driver keeps an input that reaches a new pair
/// Synthetic coverage id table for the spectrum target.
export SpectrumCovId(op_index: int, end: SpectrumEnd, ray_threw: bool): u32 {
    e := match end {
        SpectrumEnd.Agree { 0 }
        SpectrumEnd.NotComparable { 1 }
        SpectrumEnd.Mismatch { 2 }
    }
    t := if ray_threw { 1 } else { 0 }
    return Trunc[u32](0x1000 + op_index * 8 + e * 2 + t)
}

/// Whether Ray's result `got` agrees with the fallback's `want`. A fallback that answers the Fallback
/// word is the stub Fallback: not comparable. Both threw: agree.
/// Numbers agree by SameValue, so an int32 and a double of one value agree and +0 and -0 do not; anything else by
/// its word.
export CompareOutcome(got: word.Value, want: word.Value): SpectrumEnd {
    if rt.IsFallback(want) {
        return SpectrumEnd.NotComparable
    }
    if want == word.Exc || got == word.Exc {
        return if want == got { SpectrumEnd.Agree } else { SpectrumEnd.Mismatch }
    }
    if word.IsNumber(got) && word.IsNumber(want) {
        return if SameNumber(NumberOf(got), NumberOf(want)) { SpectrumEnd.Agree } else { SpectrumEnd.Mismatch }
    }
    return if got == want { SpectrumEnd.Agree } else { SpectrumEnd.Mismatch }
}

// The number a number word holds.
NumberOf(w: word.Value): f64 {
    return if word.IsInt32(w) { f64(word.UnboxInt32(w)) } else { word.UnboxDouble(w) }
}

// SameValue on numbers (ECMA-262 7.2.11 Number:sameValue): NaN equals NaN, +0 and -0 differ.
SameNumber(x: f64, y: f64): bool {
    if x != x {
        return y != y
    }
    return x == y && (x != 0.0 || (1.0 / x) == (1.0 / y))
}

/// Fuzz target body of `spectrum` (6.4). Byte 0 picks the operation, bytes 1 and 2 its operands'
/// lattice classes; a mismatch between Ray's arm and `ray-fallback` panics ('s broken property).
export FuzzSpectrum(data: []u8) {
    var hits := CovHits.New()
    FuzzSpectrumHits(mut hits, data)
}

/// FuzzSpectrum with the run's coverage id recorded in `hits` (table.mk).
export FuzzSpectrumHits(hits: mut CovHits, data: []u8) {
    op_index := InputByte(data, 0) % SpectrumOps.Len()
    run := RunSpectrum(SpectrumOps[op_index], InputByte(data, 1) % LatticeSize, InputByte(data, 2) % LatticeSize) else {
        // A fixture that cannot be built (no memory for its trusted space) is no finding about the operation.
        return
    }
    hits.Hit(SpectrumCovId(op_index, run.end, run.ray == word.Exc))
    // INVARIANT spectrum-p1: Ray's arm and ray-fallback's abstract operation agree on every operand
    Assert(run.end != SpectrumEnd.Mismatch)
}

// Byte `i` of `data` as an index, 0 past its end.
InputByte(data: []u8, i: int): int {
    return if i < data.Len() { int(data[i]) } else { 0 }
}

/// What one run of an operation gave: Ray's result, the fallback's, and their comparison.
export struct SpectrumRun {
    /// Ray's arm's result (EXC when it threw).
    export ray: word.Value
    /// `Rt.Generic<Op>`'s result.
    export fallback: word.Value
    /// The comparison.
    export end: SpectrumEnd
}

// The fixed heap under one run's arena: the one-op function's record, its image and the verifier's scratch.
const SpectrumHeapBytes = 256 << 10

/// Runs `op` on lattice classes `ka` and `kb` in Ray and in its fallback; none when the fixture cannot be built.
export RunSpectrum(op: ops.Op, ka: int, kb: int): ?SpectrumRun {
    var scratch: [SpectrumHeapBytes]u8 = [0; SpectrumHeapBytes]
    fh := mem.FixedHeap.New(mut scratch[0..SpectrumHeapBytes])
    var a := Arena.NewIn(fh.Alloc()) else {
        return none
    }
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := trusted.TrustedSpace.New(&a, mut res_tbl, 33, 1024 * 1024) else {
        return none
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    // INVARIANT spectrum-fixture: an 8-entry code table always has room for its VerifyCap
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(8, 8).Must()
    var ct := table
    run := RunInTable(mut ct, &cap, &cta, &a, op, ka, kb)
    _ = ct.FreeImages(&cta)
    ct.ReleaseWithVerifyCap(cap)
    _ = cta.Release()
    pool.Close()
    _ = ts.Teardown(mut res_tbl)
    return run
}

// Publishes the one-op function in `ct` and runs it in both; none when it cannot be published.
RunInTable(
    ct: mut trusted.CodeTable,
    cap: &trusted.VerifyCap,
    cta: &trusted.ClusterTrustedAlloc,
    a: &Arena,
    op: ops.Op,
    ka: int,
    kb: int,
): ?SpectrumRun {
    var cb := OneOpFunction(a, op, ka, kb) else {
        return none
    }
    idx := Publish(ct, cap, cta, a, mut cb) else {
        return none
    }
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes) else {
        return none
    }
    var c_blk := trusted.AgentBlock.NewUnpublished() else {
        vs.Release()
        return none
    }
    defer {
        _ = c_blk.Free()
    }
    var c := c_blk.Split()
    pk_c := c.AgentPoke()
    if !runtime.StartAgentLimits(c.CxMut(), pk_c, &vs) {
        vs.Release()
        return none
    }
    var h := roots.Heap.Of(mut c)
    run := RunBoth(mut h, mut vs, &*ct, idx, op)
    vs.Release()
    return run
}

// Pushes function `idx`'s frame and runs it in Ray, then runs `op`'s fallback on the operands the frame loaded
// (registers 1 and 2, which stay after the pop); none when the push throws.
RunBoth(h: mut roots.Heap, vs: mut stack.VmStack, ct: &trusted.CodeTable, idx: u32, op: ops.Op): ?SpectrumRun {
    e := ct.GetFunction(idx) else {
        return none
    }
    fp := h.Cx().vm_sp
    f := runtime.CallFrame(
        fn_index: idx,
        arity: e.Arity(),
        regs: e.Regs(),
        argc: 0,
        return_state: 0,
        callee: word.Undefined,
        new_target: word.Undefined,
        this: word.Undefined,
        realm: 0,
    )
    if runtime.PushFrame(h, vs, &f) != word.Undefined {
        return none
    }
    runtime.Prologue(vs, fp, e.Arity(), e.Regs(), 0)
    // Root `got` across the fallback's run below (`CS38`).
    rs := roots.Roots.New()
    got_raw := ray.Run(h, vs, ct, fp, 0)
    got_loc := rs.RootWord(got_raw) else {
        return none
    }
    h.CxMut().pending = word.Undefined
    // `ray-fallback`: the same function again through the fallback-only loop, every arm its op's fallback,
    // whatever form (value or frame) the fallback takes.
    fp2 := h.Cx().vm_sp
    if runtime.PushFrame(h, vs, &f) != word.Undefined {
        return none
    }
    runtime.Prologue(vs, fp2, e.Arity(), e.Regs(), 0)
    var want := ray.RunWith(dispatch.RunFrameFallbackOnly, h, vs, ct, fp2, fp2, 0)
    // A fallback whose body is not implemented fails as an internal error: not comparable.
    // Fallback word is (OCTAVIAN: stub until the Rt bodies are wired).
    if want == word.Exc {
        if kind := runtime.PlaceholderKind(h.Cx().pending) {
            if kind == runtime.ErrorKind.Internal {
                want = rt.Fallback
            }
        }
    }
    got := rs.DerefValue(&*h, got_loc).Word()
    run := SpectrumRun(ray: got, fallback: want, end: CompareOutcome(got, want))
    h.CxMut().pending = word.Undefined
    return some(run)
}

// The limits a one-op function needs: no intrinsic, runtime function, message or module variable.
const OneOpLimits: verify.Limits = verify.Limits(intrinsics: 0, runtime_fns: 0, messages: 0, module_vars: 0)

// A record that creates no nested function.
struct NoChildren {
    unused: u8
}

impl verify.ChildCaptures for NoChildren {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        return none
    }
}

const NoKids: NoChildren = NoChildren(unused: 0)

// Makes `cb`'s function in `ct` and verifies and publishes its image, as the generator does.
Publish(
    ct: mut trusted.CodeTable,
    cap: &trusted.VerifyCap,
    cta: &trusted.ClusterTrustedAlloc,
    a: &Arena,
    cb: mut lumen.CodeBuilder,
): lumen.LumenError|verify.VerifyError!u32 {
    rec := try cb.Build()
    idx := try lumen.MakeFunction(ct, cta, a, &rec)
    var v := verify.Verifier.New(a)
    try verify.VerifyAndPublish(mut v, a, cap, ct.States(), idx, &OneOpLimits, &NoKids)
    return idx
}

// A strict function of no parameters: r1:= class ka; r2:= class kb; r3:= r1 op r2; Return r3.
OneOpFunction(a: &Arena, op: ops.Op, ka: int, kb: int): lumen.LumenError!lumen.CodeBuilder from a {
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    cb.SetFlags(lumen.FlagStrict)
    cb.SetRegisters(3, 3)
    try EmitLattice(mut cb, 1, ka)
    try EmitLattice(mut cb, 2, kb)
    slot := try cb.AllocSlot(ops.OpMetaOf(op).slot_kind)
    _ = try cb.Emit(op, [lumen.OpReg(3), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(slot)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    return cb
}

// Loads lattice class `k` into register `r`: int32 boundaries, -0, NaN, the infinities, doubles at
// the int32 and 2^53 boundaries, a fraction, the smallest subnormal, and the four immediates.
EmitLattice(cb: mut lumen.CodeBuilder, r: u32, k: int): lumen.LumenError!void {
    match k {
        0 { try EmitInt(cb, r, 0) }
        1 { try EmitInt(cb, r, -1) }
        2 { try EmitInt(cb, r, 1) }
        3 { try EmitInt(cb, r, -2147483648) }
        4 { try EmitInt(cb, r, 2147483647) }
        5 { try EmitFloat(cb, r, -0.0) }
        6 { try EmitFloat(cb, r, 0.0 / 0.0) }
        7 { try EmitFloat(cb, r, 1.0 / 0.0) }
        8 { try EmitFloat(cb, r, -1.0 / 0.0) }
        9 { try EmitFloat(cb, r, 2147483648.0) }
        10 { try EmitFloat(cb, r, -2147483649.0) }
        11 { try EmitFloat(cb, r, 9007199254740992.0) }
        12 { try EmitFloat(cb, r, 9007199254740994.0) }
        13 { try EmitFloat(cb, r, 0.5) }
        14 { try EmitFloat(cb, r, 5e-324) }
        15 { try EmitNone(cb, ops.Op.LdUndef, r) }
        16 { try EmitNone(cb, ops.Op.LdNull, r) }
        17 { try EmitNone(cb, ops.Op.LdTrue, r) }
        _ { try EmitNone(cb, ops.Op.LdFalse, r) }
    }
}

EmitInt(cb: mut lumen.CodeBuilder, r: u32, v: i32): lumen.LumenError!void {
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(r), lumen.OpImm(v)][..])
}

EmitFloat(cb: mut lumen.CodeBuilder, r: u32, v: f64): lumen.LumenError!void {
    k := try cb.consts.AddFloat(v)
    _ = try cb.Emit(ops.Op.LdConst, [lumen.OpReg(r), lumen.OpConst(k)][..])
}

EmitNone(cb: mut lumen.CodeBuilder, op: ops.Op, r: u32): lumen.LumenError!void {
    _ = try cb.Emit(op, [lumen.OpReg(r)][..])
}
