// Why: checking builds need --ic=interpret to run IC stub op pools directly and cross-check stubs against Spectrum cases.
// What: IcInterpretSentinel, Layer, InterpretStatus, InterpretResult, StubKindForOp, IsValidStubRecord, InterpretStub, InterpretSite, VerifyStubMatchesSpec, CheckOpIcCases, IcInterpretHooks, and DefaultIcInterpretHooks.
// How: walks acquire-ordered IC stub chains up to MaxChainStubs via attach.ExecIcStub and verifies determinism and resource limits across recordings.

import oct_exec.ic
import oct_exec.ic.attach
import oct_exec.runtime
import oct_front.spectrum.build
import oct_front.spectrum.gens
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.word
import std.atomic

// OCT: `oct_front.spectrum/gens` does not yet export an `IcInterpret` generator, so
// `icinterp` runs over `oct_exec.ic/attach`'s canonical wire op-list compiler & interpreter directly and exposes the
// hooks descriptor for `oct_shell.check`.

/// Sentinel identifying `oct_checking.icinterp` in checking binaries.
export const IcInterpretSentinel: str = "OCT_CHECKING_ICINTERP_L3_70"

/// Layer witness connecting `oct_exec.ic`, `oct_exec.ic.attach`, and `oct_front.spectrum.gens`.
export Layer(): int {
    return 1 + ic.Layer() + attach.Layer() + gens.Layer()
}

/// Outcome of interpreting an IC site's chain under `--ic=interpret`.
export enum InterpretStatus {
    /// A stub's guards passed and produced a value.
    Hit
    /// Empty chain or every stub's guards missed; caller should attach/run generic fallback.
    Miss
    /// Site is marked megamorphic (`ic.MegamorphicStub`); caller should probe shape tables / generic path.
    Megamorphic
    /// Encountered a malformed stub record or wire stream (G1).
    BadStub
}

/// Result returned by `InterpretSite`.
export struct InterpretResult {
    /// Classification of the chain walk.
    export status: InterpretStatus
    /// Produced JS value when `status == InterpretStatus.Hit`; `word.Undefined` otherwise.
    export value: word.Value
    /// Stub record index that answered (for Hit) or was flagged (for BadStub); `ic.GenericStub` otherwise.
    export stub_index: u32
    /// Number of stub records inspected in the chain.
    export hops: u32
}

/// Maps an IC-capable Spectrum opcode to its `ic.StubKind*` table index, or `none` for ops without IC stubs.
export StubKindForOp(op: ops.Op): ?u8 {
    return match op {
        .GetNamed | .GetNamedOpt | .GetKeyed | .GetPrivate | .GetSuper | .GetSuperKeyed { some(ic.StubKindGet) }
        .SetNamed | .SetKeyed | .SetPrivate | .SetSuper | .SetSuperKeyed { some(ic.StubKindSet) }
        .DefineNamed | .DefineKeyed | .DefinePrivate { some(ic.StubKindDefine) }
        .HasKeyed | .HasPrivate { some(ic.StubKindHas) }
        .DeleteNamed | .DeleteKeyed { some(ic.StubKindDelete) }
        .Call | .CallUndefThis | .CallSpread | .New | .NewSpread | .SuperCall | .SuperCallSpread { some(ic.StubKindCall) }
        .GetIterator | .GetAsyncIterator { some(ic.StubKindIterate) }
        .GetGlobal | .SetGlobal | .TypeOfGlobal { some(ic.StubKindGlobal) }
        _ { none }
    }
}

/// Validates basic structural bounds on `rec` before interpreting its op list (G1).
export IsValidStubRecord(rec: &ic.StubRecord, expected_kind: ?u8): bool {
    if rec.case_id >= ic.CaseMegamorphic {
        return false
    }
    if Cast[int](rec.kind) >= ic.StubKindCount {
        return false
    }
    if k := expected_kind {
        if rec.kind != k {
            return false
        }
    }
    if rec.op_count == 0 || Cast[int](rec.op_count) > ic.MaxStubOps {
        return false
    }
    if Cast[int](rec.param_count) > ic.MaxStubParams {
        return false
    }
    return true
}

/// Interprets a single stub record `rec` using `table`'s op pool against `(env, operands)`.
/// Returns `none` on guard miss or malformed stub/wire data (G1).
export InterpretStub(
    env: mut runtime.Env,
    table: &ic.StubTable,
    rec: &ic.StubRecord,
    operands: []word.Value,
): ?word.Value {
    if !IsValidStubRecord(rec, none) {
        return none
    }
    return attach.ExecIcStub(env, table, rec, operands)
}

/// Walks the IC stub chain at `head` with acquire order and interprets each stub's op list in order
/// up to `attach.MaxChainStubs` hops (item 3).
export InterpretSite(
    env: mut runtime.Env,
    table: &ic.StubTable,
    head: &atomic.Atomic[u32],
    operands: []word.Value,
): InterpretResult {
    var cur := ic.LoadHead(head)
    if cur == ic.MegamorphicStub {
        return InterpretResult(
            status: InterpretStatus.Megamorphic,
            value: word.Undefined,
            stub_index: ic.MegamorphicStub,
            hops: 0,
        )
    }
    if cur == ic.GenericStub {
        return InterpretResult(
            status: InterpretStatus.Miss,
            value: word.Undefined,
            stub_index: ic.GenericStub,
            hops: 0,
        )
    }
    var hops: u32 = 0
    for ic.IsStubIndex(cur) && hops < attach.MaxChainStubs {
        rec := table.Record(cur)
        hops += 1
        if !IsValidStubRecord(&rec, none) {
            return InterpretResult(
                status: InterpretStatus.BadStub,
                value: word.Undefined,
                stub_index: cur,
                hops: hops,
            )
        }
        if res := attach.ExecIcStub(env, table, &rec, operands) {
            return InterpretResult(
                status: InterpretStatus.Hit,
                value: res,
                stub_index: cur,
                hops: hops,
            )
        }
        if rec.next == ic.MegamorphicStub {
            return InterpretResult(
                status: InterpretStatus.Megamorphic,
                value: word.Undefined,
                stub_index: ic.MegamorphicStub,
                hops: hops,
            )
        }
        cur = rec.next
    }
    return InterpretResult(
        status: InterpretStatus.Miss,
        value: word.Undefined,
        stub_index: ic.GenericStub,
        hops: hops,
    )
}

/// X7 reference verifier: confirms `rec`'s stub kind matches `op` and its op-pool bytes in
/// `table` match a fresh `attach.CompileIcCase(a, op, rec.case_id)` recording byte-for-byte.
export VerifyStubMatchesSpec(a: &Arena, op: ops.Op, table: &ic.StubTable, rec: &ic.StubRecord): bool {
    kind := StubKindForOp(op) else {
        return false
    }
    if !IsValidStubRecord(rec, some(kind)) {
        return false
    }
    return attach.VerifyIcStubInTableX7(a, op, table, rec)
}

/// Verifies every IC case of Spectrum operation `op` compiles cleanly within limits
/// (`<= 32` ops, `<= 5` params, `<= 8` stub regs) and satisfies X13 determinism across two recordings.
export CheckOpIcCases(a: &Arena, op: ops.Op): bool {
    var s := sem.Sem.New(a)
    build.Build(mut s, op)
    if s.Failed() {
        return false
    }
    cases := s.Cases()
    for i in 0..cases.Len() {
        if !cases[i].is_ic {
            continue
        }
        cid := Trunc[u16](i)
        c1 := attach.CompileIcCase(a, op, cid) else {
            return false
        }
        c2 := attach.CompileIcCase(a, op, cid) else {
            return false
        }
        w1 := c1.Wire()
        w2 := c2.Wire()
        if c1.op_count != c2.op_count || c1.param_count != c2.param_count || c1.reg_count != c2.reg_count || w1.Len() != w2.Len() {
            return false
        }
        for b in 0..w1.Len() {
            if w1[b] != w2[b] {
                return false
            }
        }
    }
    return true
}

/// Hooks bundle installed by `octavian_check --ic=interpret`.
export struct IcInterpretHooks {
    /// Binary presence sentinel for verification.
    export sentinel: str
    /// Chain interpreter callback.
    export interpret_site: fn(mut runtime.Env, &ic.StubTable, &atomic.Atomic[u32], []word.Value): InterpretResult
    /// X7 wire verification callback.
    export verify_x7: fn(&Arena, ops.Op, &ic.StubTable, &ic.StubRecord): bool
}

/// Returns the default `--ic=interpret` hooks bundle for `octavian_check`.
export DefaultIcInterpretHooks(): IcInterpretHooks {
    return IcInterpretHooks(
        sentinel: IcInterpretSentinel,
        interpret_site: InterpretSite,
        verify_x7: VerifyStubMatchesSpec,
    )
}
