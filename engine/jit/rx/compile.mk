// Regex JIT compiler: lowers a validated `oct_exec.regex.Program` to position-independent x86-64 machine code
// (engine docs section 9, J41; engine docs section 9.6).

import layout
import oct_exec.regex
import masm_x64

// Stack frame entry kind tags (`StackEntry.op & 7`), matching `oct_exec.regex`.
const KindChoice: u32 = 0
const KindRestore: u32 = 1
const KindLook: u32 = 2
const KindGive: u32 = 3

const PhaseNone: i32 = 0
const PhaseRequired: i32 = 1
const PhasePrefix: i32 = 2
const PhaseAnchor: i32 = 3

// Bit flags packed inside `MatchState.sticky` (`OffStateSticky`, preserved across yields by all callers and `tests_emu`).
const StateFlagSticky: i32 = 1
const StateFlagDirtyVals: i32 = 2
const StateFlagAnchorActive: i32 = 4
const StateFlagHasHit: i32 = 8
const StateMaskClearDirty: i32 = -3
const StateMaskClearHasHit: i32 = -9

const ScanWindowBytes: i32 = 65536

// Named displacement constants for `jit-disp` compliance.
const DispZero: i32 = 0
const DispOne: i32 = 1
const DispTwo: i32 = 2
const DispThree: i32 = 3
const DispFour: i32 = 4
const DispEight: i32 = 8

view struct RxComp {
    a: &Arena
    p: &regex.Program
    plan: regex.PrefilterPlan
    em: RxEmitter
    opts: RxOptions
    pc_labels: []masm_x64.Label
    epilogue_lbl: masm_x64.Label
    exit_match: masm_x64.Label
    exit_no_match: masm_x64.Label
    yield_budget: masm_x64.Label
    yield_interrupted: masm_x64.Label
    yield_stack_full: masm_x64.Label
    pc_dispatch: masm_x64.Label
    sub_unit_at: masm_x64.Label
    sub_unit_back: masm_x64.Label
    sub_set_val: masm_x64.Label
    unit_at_rets: List[masm_x64.Label]
    unit_back_rets: List[masm_x64.Label]
    set_val_rets: List[masm_x64.Label]
    set_subs: []masm_x64.Label
    set_rets: List[List[masm_x64.Label]]
    phase_req_lbl: masm_x64.Label
    phase_pfx_lbl: masm_x64.Label
    phase_anchor_lbl: masm_x64.Label
    anchor_lead_hit_lbl: masm_x64.Label
    enter_attempt_lbl: masm_x64.Label
    yield_stubs: List[YieldStub]
}

struct YieldStub {
    lbl: masm_x64.Label
    pc: u32
    kind: u8
}

const YieldBudgetUndo: u8 = 0
const YieldIntUndo: u8 = 1
const YieldStackUndo: u8 = 2

type InternalCompileError = layout.CompileError | OutOfMemory

/// Compiles `p` to position-independent x86-64 machine code under `opts`.
/// Returns `CompileError` (`Unsupported`, `Limit`, or `Internal`) without panicking on any input (G1, J2).
export Compile(a: &Arena, p: &regex.Program, opts: RxOptions): layout.CompileError!CompiledRegex from a {
    return CompileInner(a, p, opts) else e {
        match e {
            OutOfMemory { fail ErrLimit() }
            layout.CompileError(kind: k) { fail layout.CompileError(kind: k) }
        }
    }
}

CompileInner(a: &Arena, p: &regex.Program, opts: RxOptions): InternalCompileError!CompiledRegex from a {
    try ValidateProgram(p, opts)

    var scratch := try a.Sub()
    defer scratch.Free()

    n_insts := p.insts.Len()
    n_sets := p.sets.Len()

    var em := RxEmitter.NewWithKey(&scratch, opts.features, opts.blinding_key)
    var pc_labels := try scratch.Slice[masm_x64.Label](n_insts)
    for i in 0..n_insts {
        pc_labels[i] = em.NewLabel()
    }
    var set_subs := try scratch.Slice[masm_x64.Label](n_sets)
    var set_rets := List[List[masm_x64.Label]].New(&scratch)
    for i in 0..n_sets {
        set_subs[i] = em.NewLabel()
        try set_rets.Push(List[masm_x64.Label].New(&scratch))
    }

    epilogue_lbl := em.NewLabel()
    exit_match := em.NewLabel()
    exit_no_match := em.NewLabel()
    yield_budget := em.NewLabel()
    yield_interrupted := em.NewLabel()
    yield_stack_full := em.NewLabel()
    pc_dispatch := em.NewLabel()
    sub_unit_at := em.NewLabel()
    sub_unit_back := em.NewLabel()
    sub_set_val := em.NewLabel()
    phase_req_lbl := em.NewLabel()
    phase_pfx_lbl := em.NewLabel()
    phase_anchor_lbl := em.NewLabel()
    anchor_lead_hit_lbl := em.NewLabel()
    enter_attempt_lbl := em.NewLabel()
    plan := regex.AnalyzeProgramPrefilter(p)

    var c := RxComp(
        a: &scratch,
        p: p,
        plan: plan,
        em: em,
        opts: opts,
        pc_labels: pc_labels[..],
        epilogue_lbl: epilogue_lbl,
        exit_match: exit_match,
        exit_no_match: exit_no_match,
        yield_budget: yield_budget,
        yield_interrupted: yield_interrupted,
        yield_stack_full: yield_stack_full,
        pc_dispatch: pc_dispatch,
        sub_unit_at: sub_unit_at,
        sub_unit_back: sub_unit_back,
        sub_set_val: sub_set_val,
        unit_at_rets: List[masm_x64.Label].New(&scratch),
        unit_back_rets: List[masm_x64.Label].New(&scratch),
        set_val_rets: List[masm_x64.Label].New(&scratch),
        set_subs: set_subs[..],
        set_rets: set_rets,
        phase_req_lbl: phase_req_lbl,
        phase_pfx_lbl: phase_pfx_lbl,
        phase_anchor_lbl: phase_anchor_lbl,
        anchor_lead_hit_lbl: anchor_lead_hit_lbl,
        enter_attempt_lbl: enter_attempt_lbl,
        yield_stubs: List[YieldStub].New(&scratch),
    )

    pro := c.em.EmitPrologue(opts.abi, opts.code_index, opts.ibt)
    c.EmitEntryDispatch()
    try c.EmitPrefilters()
    try c.EmitInstructions()
    c.EmitYieldStubs()
    try c.EmitSubroutines()
    epilogue_off := c.EmitExits()

    if c.em.Failure() == masm_x64.Fault.OutOfMemory {
        fail ErrLimit()
    }
    if c.em.Offset() > MaxJitCodeBytes {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    c.em.Finish() else e {
        if c.em.Failure() == masm_x64.Fault.OutOfMemory {
            fail ErrLimit()
        }
        fail e
    }
    if c.em.Offset() > MaxJitCodeBytes {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }

    src_bytes := c.em.Bytes()
    src_relocs := c.em.Relocs()
    out_bytes := try a.Slice[u8](src_bytes.Len())
    out_bytes.CopyFrom(src_bytes)
    out_relocs := try a.Slice[masm_x64.Reloc](src_relocs.Len())
    out_relocs.CopyFrom(src_relocs)

    return CompiledRegex(
        bytes: out_bytes[..],
        code_len: c.em.CodeLen(),
        relocs: out_relocs[..],
        abi: opts.abi,
        features: opts.features,
        ibt: opts.ibt,
        nslots: p.slots,
        nregs: p.regs,
        frame_size: pro.frame_size,
        body_offset: pro.body_offset,
        epilogue_offset: epilogue_off,
    )
}

RxComp.NeedsPhaseRequired(&self): bool {
    return self.p.analysis.required.IsSome() &&
        self.plan.kind != regex.PrefilterKind.AnchorLeadClass &&
        self.plan.kind != regex.PrefilterKind.AnchorLit
}

// Leftmost offset of `p.analysis.required` inside `AnchorLit`'s literal `lit`, or `none`.
// Because `hit_byte` is the FIRST occurrence of `req` at `>= start_byte`, every valid match of `lit` at
// `pos >= start_byte` satisfies `pos + req_off >= hit_byte`, so `pos >= hit_byte - req_off` is sound.
RxComp.AnchorLitReqOffset(&self): ?int {
    if self.plan.kind != regex.PrefilterKind.AnchorLit {
        return none
    }
    req := self.p.analysis.required else { return none }
    lit_s := Cast[int](self.plan.lit_start)
    lit_n := Cast[int](self.plan.lit_len)
    for i in 0..lit_n {
        if self.p.bytes[lit_s + i] == req {
            return some(i)
        }
    }
    return none
}

// True when `AnchorLeadClass`'s anchor byte equals `p.analysis.required`.
RxComp.AnchorLeadMatchesReq(&self): bool {
    if self.plan.kind != regex.PrefilterKind.AnchorLeadClass {
        return false
    }
    req := self.p.analysis.required else { return false }
    return req == self.plan.anchor_byte
}

// Emits the initial entry / resume dispatch after the prologue.
RxComp.EmitEntryDispatch(mut self) {
    // Validate MatchState buffer invariants on entry so undersized/corrupt state never accesses OOB.
    total_vals := Trunc[i32](Cast[int](self.p.slots + self.p.regs))
    self.em.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateValsLen), total_vals)
    self.em.enc.JccRelax(masm_x64.Cond.B, self.exit_no_match)
    self.em.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateValsPtr), DispZero)
    self.em.enc.JccRelax(masm_x64.Cond.E, self.exit_no_match)
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Plus(RegState, OffStateStackTop))
    self.em.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Plus(RegState, OffStateStackCap))
    self.em.enc.JccRelax(masm_x64.Cond.A, self.exit_no_match)
    stack_ok := self.em.NewLabel()
    self.em.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStackCap), DispZero)
    self.em.enc.JccRelax(masm_x64.Cond.E, stack_ok)
    self.em.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStackPtr), DispZero)
    self.em.enc.JccRelax(masm_x64.Cond.E, self.exit_no_match)
    self.em.Bind(stack_ok)

    fresh := self.em.NewLabel()
    self.em.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateResume), 0)
    self.em.enc.JccRelax(masm_x64.Cond.E, fresh)

    // Resume path: check active phase (1=Required, 2=Prefix, 3=Anchor, 0=VM pc).
    self.em.enc.MovRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Mem.Plus(RegState, OffStatePhase))
    if self.plan.kind != regex.PrefilterKind.None {
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, PhaseAnchor)
        self.em.enc.JccRelax(masm_x64.Cond.E, self.phase_anchor_lbl)
    }
    if self.NeedsPhaseRequired() {
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, PhaseRequired)
        self.em.enc.JccRelax(masm_x64.Cond.E, self.phase_req_lbl)
    }
    if self.p.analysis.prefix.Len() > 0 && !self.p.analysis.anchored_start {
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, PhasePrefix)
        self.em.enc.JccRelax(masm_x64.Cond.E, self.phase_pfx_lbl)
    }
    self.em.enc.MovRM(masm_x64.Width.W64, RegLoc, masm_x64.Mem.Plus(RegState, OffStateResumeLoc))
    self.em.enc.MovRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Mem.Plus(RegState, OffStateResumePc))
    self.em.enc.JmpRelax(self.pc_dispatch)

    // Fresh search entry.
    self.em.Bind(fresh)
    if self.p.analysis.anchored_start {
        self.em.enc.TestRR(masm_x64.Width.W64, RegLoc, RegLoc)
        self.em.enc.JccRelax(masm_x64.Cond.Ne, self.exit_no_match)
    }
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStartLoc), RegLoc)
    if self.plan.kind == regex.PrefilterKind.AnchorLeadClass || self.plan.kind == regex.PrefilterKind.AnchorLit {
        self.em.enc.TestMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateFlagSticky)
        self.em.enc.JccRelax(masm_x64.Cond.Ne, self.enter_attempt_lbl)
        self.em.enc.TestRI(masm_x64.Width.W32, RegLoc, 1)
        self.em.enc.JccRelax(masm_x64.Cond.Ne, self.enter_attempt_lbl)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLoc)
        self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rax, 1)
        if self.plan.min_before > 0 {
            self.em.enc.AluRI(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.Rax, Trunc[i32](self.plan.min_before))
        }
        if self.AnchorLeadMatchesReq() {
            // : reuse caller's `simd.IndexByte` hit offset (`OffStateScanAt`) when `>= start_byte + min_before`
            // and jump straight to `anchor_lead_hit_lbl` (zero duplicate SIMD byte scan!).
            no_hit_alc := self.em.NewLabel()
            self.em.enc.TestMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateFlagHasHit)
            self.em.enc.JccRelax(masm_x64.Cond.E, no_hit_alc)
            self.em.enc.AluMI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateMaskClearHasHit)
            self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rsi, masm_x64.Mem.Plus(RegState, OffStateScanAt))
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rsi, masm_x64.Gpr.Rax)
            self.em.enc.JccRelax(masm_x64.Cond.B, no_hit_alc)
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rsi, RegLen)
            self.em.enc.JccRelax(masm_x64.Cond.Ae, self.exit_no_match)
            self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStatePhase), PhaseAnchor)
            self.em.enc.AluMI(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateFlagAnchorActive)
            self.em.enc.JmpRelax(self.anchor_lead_hit_lbl)
            self.em.Bind(no_hit_alc)
        } else if req_off := self.AnchorLitReqOffset() {
            // : advance `scan_at` to `max(start_byte + min_before, hit_byte - req_off)` so `EmitPhaseAnchorLit`'s
            // 1-byte check hits immediately on exact URL/literal matches with zero duplicate SIMD byte scan!
            no_hit_al := self.em.NewLabel()
            self.em.enc.TestMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateFlagHasHit)
            self.em.enc.JccRelax(masm_x64.Cond.E, no_hit_al)
            self.em.enc.AluMI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateMaskClearHasHit)
            self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(RegState, OffStateScanAt))
            if req_off > 0 {
                self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Mem.Plus(masm_x64.Gpr.Rax, Trunc[i32](req_off)))
                self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rdx)
                self.em.enc.JccRelax(masm_x64.Cond.Be, no_hit_al)
                self.em.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rcx, Trunc[i32](req_off))
            } else {
                self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rax)
                self.em.enc.JccRelax(masm_x64.Cond.Be, no_hit_al)
            }
            self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rcx)
            self.em.Bind(no_hit_al)
        }
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateScanAt), masm_x64.Gpr.Rax)
        self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStatePhase), PhaseAnchor)
        self.em.enc.AluMI(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateFlagAnchorActive)
        self.em.enc.JmpRelax(self.phase_anchor_lbl)
    } else if self.NeedsPhaseRequired() {
        req_has_hit := self.em.NewLabel()
        self.em.enc.TestMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateFlagHasHit)
        self.em.enc.JccRelax(masm_x64.Cond.Ne, req_has_hit)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLoc)
        self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rax, 1)
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateScanAt), masm_x64.Gpr.Rax)
        self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStatePhase), PhaseRequired)
        self.em.enc.JmpRelax(self.phase_req_lbl)

        self.em.Bind(req_has_hit)
        self.em.enc.AluMI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateMaskClearHasHit)
        req_val := self.p.analysis.required else { u8(0) }
        has_pfx_req0 := self.p.analysis.prefix.Len() > 0 && !self.p.analysis.anchored_start &&
            self.p.analysis.required.IsSome() && req_val == self.p.analysis.prefix[0]
        if has_pfx_req0 {
            self.em.enc.TestMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateFlagSticky)
            self.em.enc.JccRelax(masm_x64.Cond.Ne, self.enter_attempt_lbl)
            self.em.enc.TestRI(masm_x64.Width.W32, RegLoc, 1)
            self.em.enc.JccRelax(masm_x64.Cond.Ne, self.enter_attempt_lbl)
            self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStatePhase), PhasePrefix)
            self.em.enc.JmpRelax(self.phase_pfx_lbl)
        } else {
            self.em.enc.JmpRelax(self.enter_attempt_lbl)
        }
    } else {
        self.em.enc.JmpRelax(self.enter_attempt_lbl)
    }
}

// Unblinds 128-bit ASCII bitmap `(lo, hi)` into `(dst_lo, dst_hi)` using `tmp_addr` (clobbers `tmp_addr`).
RxComp.EmitLoadAsciiBitmap(
    mut self,
    lo: u64,
    hi: u64,
    dst_lo: masm_x64.Gpr,
    dst_hi: masm_x64.Gpr,
    tmp_addr: masm_x64.Gpr,
) {
    k := self.em.Mask64PairFor(lo, hi)
    bmp := self.em.enc.Const128(lo ^ k, hi ^ k)
    key := self.em.enc.Const64(k)
    self.em.enc.Lea(masm_x64.Width.W64, tmp_addr, masm_x64.Mem.Rip(bmp))
    self.em.enc.MovRM(masm_x64.Width.W64, dst_lo, masm_x64.Mem.At(tmp_addr))
    self.em.enc.AluRM(masm_x64.AluOp.Xor, masm_x64.Width.W64, dst_lo, masm_x64.Mem.Rip(key))
    self.em.enc.MovRM(masm_x64.Width.W64, dst_hi, masm_x64.Mem.Plus(tmp_addr, DispEight))
    self.em.enc.AluRM(masm_x64.AluOp.Xor, masm_x64.Width.W64, dst_hi, masm_x64.Mem.Rip(key))
}

// Emits `Enter` (PhasePrefix / PhaseAnchor / direct VM start) and all prefilter scan loops.
RxComp.EmitPrefilters(mut self): InternalCompileError!void {
    has_pfx := self.p.analysis.prefix.Len() > 0 && !self.p.analysis.anchored_start

    self.em.Bind(self.enter_attempt_lbl)
    if has_pfx {
        direct := self.em.NewLabel()
        self.em.enc.TestMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateFlagSticky)
        self.em.enc.JccRelax(masm_x64.Cond.Ne, direct)

        // PrefixScan(start): if odd, start at byte + 4; else byte.
        even := self.em.NewLabel()
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLoc)
        self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rax, 1)
        self.em.enc.TestRI(masm_x64.Width.W32, RegLoc, 1)
        self.em.enc.JccRelax(masm_x64.Cond.E, even)
        self.em.enc.AluRI(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.Rax, 4)
        self.em.Bind(even)
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateScanAt), masm_x64.Gpr.Rax)
        self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStatePhase), PhasePrefix)
        self.em.enc.JmpRelax(self.phase_pfx_lbl)

        self.em.Bind(direct)
    } else if self.plan.kind == regex.PrefilterKind.FirstAscii {
        direct_fa := self.em.NewLabel()
        self.em.enc.TestMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateFlagSticky)
        self.em.enc.JccRelax(masm_x64.Cond.Ne, direct_fa)
        self.em.enc.TestRI(masm_x64.Width.W32, RegLoc, 1)
        self.em.enc.JccRelax(masm_x64.Cond.Ne, direct_fa)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLoc)
        self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rax, 1)
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateScanAt), masm_x64.Gpr.Rax)
        self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStatePhase), PhaseAnchor)
        self.em.enc.JmpRelax(self.phase_anchor_lbl)

        self.em.Bind(direct_fa)
    }
    self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStatePhase), PhaseNone)
    self.em.enc.JmpRelax(self.pc_labels[Cast[int](self.p.start)])

    if self.NeedsPhaseRequired() {
        if req := self.p.analysis.required {
            self.em.Bind(self.phase_req_lbl)
            self.EmitPrefilterPoll()
            self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rsi, masm_x64.Mem.Plus(RegState, OffStateScanAt))
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rsi, RegLen)
            self.em.enc.JccRelax(masm_x64.Cond.Ae, self.exit_no_match)

            win_end := self.em.NewLabel()
            self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Mem.Plus(masm_x64.Gpr.Rsi, ScanWindowBytes))
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rdi, RegLen)
            self.em.enc.JccRelax(masm_x64.Cond.Be, win_end)
            self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdi, RegLen)
            self.em.Bind(win_end)

            req_found := self.em.NewLabel()
            req_miss := self.em.NewLabel()
            self.em.EmitSimdByteScan(req, RegInput, masm_x64.Gpr.Rsi, masm_x64.Gpr.Rdi, req_found, req_miss)

            self.em.Bind(req_miss)
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rdi, RegLen)
            self.em.enc.JccRelax(masm_x64.Cond.Ae, self.exit_no_match)
            self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateScanAt), masm_x64.Gpr.Rdi)
            self.em.enc.JmpRelax(self.phase_req_lbl)

            self.em.Bind(req_found)
            self.em.enc.MovRM(masm_x64.Width.W64, RegLoc, masm_x64.Mem.Plus(RegState, OffStateStartLoc))
            self.em.enc.JmpRelax(self.enter_attempt_lbl)
        }
    }

    if self.plan.kind == regex.PrefilterKind.AnchorLeadClass {
        self.EmitPhaseAnchorLeadClass()
    } else if self.plan.kind == regex.PrefilterKind.AnchorLit {
        try self.EmitPhaseAnchorLit()
    } else if self.plan.kind == regex.PrefilterKind.FirstAscii {
        self.EmitPhaseFirstAscii()
    }

    if has_pfx {
        pfx := self.p.analysis.prefix
        plen := pfx.Len()
        self.em.Bind(self.phase_pfx_lbl)
        self.EmitPrefilterPoll()
        self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rsi, masm_x64.Mem.Plus(RegState, OffStateScanAt))
        self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Plus(masm_x64.Gpr.Rsi, Trunc[i32](plen)))
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLen)
        self.em.enc.JccRelax(masm_x64.Cond.A, self.exit_no_match)

        // Limit for needle[0] = min(scan_at + ScanWindowBytes, b_len - plen + 1).
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R8, RegLen)
        self.em.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.R8, Trunc[i32](plen - 1))
        self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Mem.Plus(masm_x64.Gpr.Rsi, ScanWindowBytes))
        lim_ok := self.em.NewLabel()
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Gpr.R8)
        self.em.enc.JccRelax(masm_x64.Cond.Be, lim_ok)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Gpr.R8)
        self.em.Bind(lim_ok)

        pfx_scan := self.em.NewLabel()
        pfx_cand := self.em.NewLabel()
        pfx_miss := self.em.NewLabel()
        pfx_retry := self.em.NewLabel()
        // Fast 1-byte check at `rsi` (handles hit-offset forwarding with zero SIMD setup; `rsi + plen <= RegLen` guarantees in-bounds).
        self.em.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rsi, masm_x64.Scale.S1, DispZero), i32(pfx[0]))
        self.em.enc.JccRelax(masm_x64.Cond.E, pfx_cand)
        self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rsi)
        self.em.Bind(pfx_scan)
        self.em.EmitSimdByteScan(pfx[0], RegInput, masm_x64.Gpr.Rsi, masm_x64.Gpr.Rdi, pfx_cand, pfx_miss)

        self.em.Bind(pfx_cand)
        if plen > 1 {
            // Verify prefix[1..plen] at [r12 + rsi + 1..].
            try self.EmitPrefixTailCompare(pfx[1..], pfx_retry)
        }
        // Matched full prefix at byte `rsi`!
        self.em.enc.Lea(masm_x64.Width.W64, RegLoc, masm_x64.Mem.Indexed(masm_x64.Gpr.Rsi, masm_x64.Gpr.Rsi, masm_x64.Scale.S1, DispZero))
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStartLoc), RegLoc)
        self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStatePhase), PhaseNone)
        self.em.enc.JmpRelax(self.pc_labels[Cast[int](self.p.start)])

        if plen > 1 {
            self.em.Bind(pfx_retry)
            self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rsi)
            self.em.enc.JmpRelax(pfx_scan)
        }

        self.em.Bind(pfx_miss)
        self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Plus(RegState, OffStateScanAt))
        self.em.enc.AluRI(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.Rax, ScanWindowBytes)
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLen)
        self.em.enc.JccRelax(masm_x64.Cond.Ae, self.exit_no_match)
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateScanAt), masm_x64.Gpr.Rax)
        self.em.enc.JmpRelax(self.phase_pfx_lbl)
    }
}

// Emits `PhaseAnchor` for `AnchorLeadClass` (`<ascii_class>{min,} <anchor_byte>`):
// SIMD-scans for `anchor_byte`, then reverse-scans the leading ASCII class bitmap to jump directly to the earliest start.
RxComp.EmitPhaseAnchorLeadClass(mut self) {
    self.em.Bind(self.phase_anchor_lbl)
    self.EmitPrefilterPoll()
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rsi, masm_x64.Mem.Plus(RegState, OffStateScanAt))
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rsi, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, self.exit_no_match)

    win_end := self.em.NewLabel()
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Mem.Plus(masm_x64.Gpr.Rsi, ScanWindowBytes))
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rdi, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.Be, win_end)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdi, RegLen)
    self.em.Bind(win_end)

    // Unblind the leading ASCII class bitmap ONCE into `r8` (lo) and `r9` (hi) — preserved by `EmitSimdByteScan`.
    self.EmitLoadAsciiBitmap(self.plan.ascii_lo, self.plan.ascii_hi, masm_x64.Gpr.R8, masm_x64.Gpr.R9, masm_x64.Gpr.Rax)

    scan_loop := self.em.NewLabel()
    found := self.em.NewLabel()
    miss := self.em.NewLabel()
    rev_loop := self.em.NewLabel()
    rev_done := self.em.NewLabel()
    skip_anchor := self.em.NewLabel()

    self.em.Bind(scan_loop)
    self.em.EmitSimdByteScan(self.plan.anchor_byte, RegInput, masm_x64.Gpr.Rsi, masm_x64.Gpr.Rdi, found, miss)

    self.em.Bind(found)
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Mem.Plus(RegState, OffStateStartLoc))
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.R10, 1)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rsi)

    self.em.Bind(rev_loop)
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.R10)
    self.em.enc.JccRelax(masm_x64.Cond.Be, rev_done)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Mem.Plus(masm_x64.Gpr.Rcx, -DispOne))
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rdx, masm_x64.Scale.S1, DispZero))
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 128)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, rev_done)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R11, masm_x64.Gpr.R8)
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 64)
    self.em.enc.CmovRR(masm_x64.Cond.Ae, masm_x64.Width.W64, masm_x64.Gpr.R11, masm_x64.Gpr.R9)
    self.em.enc.BtRR(masm_x64.Width.W64, masm_x64.Gpr.R11, masm_x64.Gpr.Rax)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, rev_done)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rdx)
    self.em.enc.JmpRelax(rev_loop)

    self.em.Bind(rev_done)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rsi)
    self.em.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rcx)
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rax, Trunc[i32](self.plan.min_before))
    self.em.enc.JccRelax(masm_x64.Cond.B, skip_anchor)

    // Save `anchor_pos` in `OffStateScanAt` and `start_loc = rcx << 1` in `OffStateStartLoc`.
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateScanAt), masm_x64.Gpr.Rsi)
    self.em.enc.Lea(masm_x64.Width.W64, RegLoc, masm_x64.Mem.Indexed(masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispZero))
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStartLoc), RegLoc)
    self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStatePhase), PhaseNone)
    if self.plan.direct_jump {
        // : commit pre-saves (`rcx << 1`) and post-saves (`rsi << 1`) directly and jump past the leading class + anchor
        // with zero forward rescan. `StateFlagDirtyVals` guarantees clean reset if suffix fails and restarts.
        if self.plan.pre_save_count > 0 || self.plan.post_save_count > 0 {
            self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Plus(RegState, OffStateValsPtr))
            for i in 0..int(self.plan.pre_save_count) {
                slot_off := Trunc[i32](Cast[int](self.plan.pre_saves[i]) * SizeOfU64)
                self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R8, slot_off), RegLoc)
            }
            if self.plan.post_save_count > 0 {
                self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Mem.Indexed(masm_x64.Gpr.Rsi, masm_x64.Gpr.Rsi, masm_x64.Scale.S1, DispZero))
                for i in 0..int(self.plan.post_save_count) {
                    slot_off := Trunc[i32](Cast[int](self.plan.post_saves[i]) * SizeOfU64)
                    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R8, slot_off), masm_x64.Gpr.Rdx)
                }
            }
            self.em.enc.AluMI(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateFlagDirtyVals)
        }
        adv_loc := Trunc[i32](self.plan.anchor_advance * 2)
        self.em.enc.Lea(masm_x64.Width.W64, RegLoc, masm_x64.Mem.Indexed(masm_x64.Gpr.Rsi, masm_x64.Gpr.Rsi, masm_x64.Scale.S1, adv_loc))
        self.em.enc.JmpRelax(self.pc_labels[Cast[int](self.plan.anchor_after_pc)])
    } else {
        self.em.enc.JmpRelax(self.pc_labels[Cast[int](self.p.start)])
    }

    self.em.Bind(skip_anchor)
    self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rsi)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Indexed(masm_x64.Gpr.Rsi, masm_x64.Gpr.Rsi, masm_x64.Scale.S1, DispZero))
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStartLoc), masm_x64.Gpr.Rax)
    self.em.enc.JmpRelax(scan_loop)

    self.em.Bind(miss)
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rdi, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, self.exit_no_match)
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateScanAt), masm_x64.Gpr.Rdi)
    self.em.enc.JmpRelax(self.phase_anchor_lbl)

    if self.AnchorLeadMatchesReq() {
        // direct hit-offset entry (`rsi = hit_byte` already verified `>= start_byte + min_before` and `< RegLen`):
        // compute window end `rdi`, unblind `(r8, r9)`, verify `subj[rsi] == anchor_byte`, and jump straight to `found`.
        self.em.Bind(self.anchor_lead_hit_lbl)
        hit_win_end := self.em.NewLabel()
        self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Mem.Plus(masm_x64.Gpr.Rsi, ScanWindowBytes))
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rdi, RegLen)
        self.em.enc.JccRelax(masm_x64.Cond.Be, hit_win_end)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdi, RegLen)
        self.em.Bind(hit_win_end)
        self.EmitLoadAsciiBitmap(self.plan.ascii_lo, self.plan.ascii_hi, masm_x64.Gpr.R8, masm_x64.Gpr.R9, masm_x64.Gpr.Rax)
        self.em.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rsi, masm_x64.Scale.S1, DispZero), i32(self.plan.anchor_byte))
        self.em.enc.JccRelax(masm_x64.Cond.E, found)
        self.em.enc.JmpRelax(scan_loop)
    }
}

// Emits `PhaseAnchor` for `AnchorLit` (`<bounded ASCII prefix [min_before..max_before]> <lit>`):
// SIMD-scans for `lit[rare_off]`, verifies `lit`, and jumps to the earliest valid start in `[pos - max_before .. pos - min_before]`.
RxComp.EmitPhaseAnchorLit(mut self): InternalCompileError!void {
    lit_s := Cast[int](self.plan.lit_start)
    lit_n := Cast[int](self.plan.lit_len)
    lit := self.p.bytes[lit_s..lit_s + lit_n]
    rare_off := Cast[int](self.plan.rare_off)
    rare_b := lit[rare_off]
    tail_after_rare := lit_n - 1 - rare_off
    min_b := Trunc[i32](self.plan.min_before)
    max_b := Trunc[i32](self.plan.max_before)

    self.em.Bind(self.phase_anchor_lbl)
    self.EmitPrefilterPoll()
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rsi, masm_x64.Mem.Plus(RegState, OffStateScanAt))
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Plus(masm_x64.Gpr.Rsi, Trunc[i32](lit_n)))
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.A, self.exit_no_match)

    if rare_off > 0 {
        self.em.enc.AluRI(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.Rsi, Trunc[i32](rare_off))
    }
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R8, RegLen)
    if tail_after_rare > 0 {
        self.em.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.R8, Trunc[i32](tail_after_rare))
    }
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Mem.Plus(masm_x64.Gpr.Rsi, ScanWindowBytes))
    lim_ok := self.em.NewLabel()
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Gpr.R8)
    self.em.enc.JccRelax(masm_x64.Cond.Be, lim_ok)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Gpr.R8)
    self.em.Bind(lim_ok)

    scan_loop := self.em.NewLabel()
    cand := self.em.NewLabel()
    miss := self.em.NewLabel()
    retry := self.em.NewLabel()

    // fast 1-byte check at `rsi` (handles exact `hit_byte - req_off` forwarding with zero SIMD setup; `rsi < RegLen` guaranteed).
    self.em.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rsi, masm_x64.Scale.S1, DispZero), i32(rare_b))
    self.em.enc.JccRelax(masm_x64.Cond.E, cand)
    self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rsi)

    self.em.Bind(scan_loop)
    self.em.EmitSimdByteScan(rare_b, RegInput, masm_x64.Gpr.Rsi, masm_x64.Gpr.Rdi, cand, miss)

    self.em.Bind(cand)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Gpr.Rsi)
    if rare_off > 0 {
        self.em.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.R10, Trunc[i32](rare_off))
    }
    if rare_off == 0 {
        self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.R10, masm_x64.Scale.S1, DispOne))
        try self.EmitBytesEqualAt(masm_x64.Gpr.R8, lit[1..], retry)
    } else {
        self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.R10, masm_x64.Scale.S1, DispZero))
        try self.EmitBytesEqualAt(masm_x64.Gpr.R8, lit[..], retry)
    }

    if self.plan.direct_jump {
        // direct-jump `AnchorLit`: verify the finite prefix literal alternatives directly before `r10`
        // (longest first -> leftmost start), commit `pre_saves`, and jump past `lit` with `stack_top == 0`!
        // `OffStateStartLoc` stays unchanged as the original search lower bound across restarts.
        self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Plus(RegState, OffStateStartLoc))
        self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rax, 1)
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Gpr.Rax)
        self.em.enc.JccRelax(masm_x64.Cond.B, retry)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R11, masm_x64.Gpr.R10)
        self.em.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.R11, masm_x64.Gpr.Rax)

        alt_cnt := int(self.plan.alt_count)
        alt_matched := self.em.NewLabel()
        for i in 0..alt_cnt {
            plen := int(self.plan.alt_lens[i])
            next_alt := if i + 1 < alt_cnt { self.em.NewLabel() } else { retry }
            self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R11, Trunc[i32](plen))
            self.em.enc.JccRelax(masm_x64.Cond.B, next_alt)
            self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R9, masm_x64.Gpr.R10)
            self.em.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.R9, Trunc[i32](plen))
            self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.R9, masm_x64.Scale.S1, DispZero))
            alt_buf := self.plan.alt_bytes[i]
            try self.EmitBytesEqualAt(masm_x64.Gpr.R8, alt_buf[0..plen], next_alt)
            if i + 1 < alt_cnt {
                self.em.enc.JmpRelax(alt_matched)
                self.em.Bind(next_alt)
            }
        }
        self.em.Bind(alt_matched)
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateScanAt), masm_x64.Gpr.R10)
        self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStatePhase), PhaseNone)
        if self.plan.pre_save_count > 0 {
            self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Mem.Indexed(masm_x64.Gpr.R9, masm_x64.Gpr.R9, masm_x64.Scale.S1, DispZero))
            self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Plus(RegState, OffStateValsPtr))
            for i in 0..int(self.plan.pre_save_count) {
                slot_off := Trunc[i32](Cast[int](self.plan.pre_saves[i]) * SizeOfU64)
                self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R8, slot_off), masm_x64.Gpr.Rdx)
            }
            self.em.enc.AluMI(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateFlagDirtyVals)
        }
        lit_loc := Trunc[i32](lit_n * 2)
        self.em.enc.Lea(masm_x64.Width.W64, RegLoc, masm_x64.Mem.Indexed(masm_x64.Gpr.R10, masm_x64.Gpr.R10, masm_x64.Scale.S1, lit_loc))
        self.em.enc.JmpRelax(self.pc_labels[Cast[int](self.plan.anchor_after_pc)])
    } else {
        lo_zero_done := self.em.NewLabel()
        lo_min_ok := self.em.NewLabel()
        first_loop := self.em.NewLabel()
        first_inc := self.em.NewLabel()
        first_ok := self.em.NewLabel()

        // `r10` = verified anchor start byte; compute candidate window `[lo .. hi]`.
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R10, min_b)
        self.em.enc.JccRelax(masm_x64.Cond.B, retry)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R11, masm_x64.Gpr.R10)
        self.em.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.R11, min_b)

        self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rcx, 0)
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R10, max_b)
        self.em.enc.JccRelax(masm_x64.Cond.Be, lo_zero_done)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.R10)
        self.em.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rcx, max_b)
        self.em.Bind(lo_zero_done)

        self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Plus(RegState, OffStateStartLoc))
        self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rax, 1)
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rax)
        self.em.enc.JccRelax(masm_x64.Cond.Ae, lo_min_ok)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rax)
        self.em.Bind(lo_min_ok)

        if self.plan.has_first_ascii {
            self.EmitLoadAsciiBitmap(self.plan.ascii_lo, self.plan.ascii_hi, masm_x64.Gpr.R8, masm_x64.Gpr.R9, masm_x64.Gpr.Rax)
            self.em.Bind(first_loop)
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.R11)
            self.em.enc.JccRelax(masm_x64.Cond.A, retry)
            self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispZero))
            self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 128)
            self.em.enc.JccRelax(masm_x64.Cond.Ae, first_inc)
            self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.R8)
            self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 64)
            self.em.enc.CmovRR(masm_x64.Cond.Ae, masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.R9)
            self.em.enc.BtRR(masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.Rax)
            self.em.enc.JccRelax(masm_x64.Cond.B, first_ok)
            self.em.Bind(first_inc)
            self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rcx)
            self.em.enc.JmpRelax(first_loop)
        } else {
            self.em.Bind(first_loop)
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.R11)
            self.em.enc.JccRelax(masm_x64.Cond.A, retry)
            self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispZero))
            self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 128)
            self.em.enc.JccRelax(masm_x64.Cond.B, first_ok)
            self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rcx)
            self.em.enc.JmpRelax(first_loop)
        }

        self.em.Bind(first_ok)
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateScanAt), masm_x64.Gpr.R10)
        self.em.enc.Lea(masm_x64.Width.W64, RegLoc, masm_x64.Mem.Indexed(masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispZero))
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStartLoc), RegLoc)
        self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStatePhase), PhaseNone)
        self.em.enc.JmpRelax(self.pc_labels[Cast[int](self.p.start)])
    }

    self.em.Bind(retry)
    self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rsi)
    self.em.enc.JmpRelax(scan_loop)

    self.em.Bind(miss)
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Plus(RegState, OffStateScanAt))
    self.em.enc.AluRI(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.Rax, ScanWindowBytes)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(masm_x64.Gpr.Rax, Trunc[i32](lit_n)))
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.A, self.exit_no_match)
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateScanAt), masm_x64.Gpr.Rax)
    self.em.enc.JmpRelax(self.phase_anchor_lbl)
}

// Emits `PhaseAnchor` for `FirstAscii`: skips leading bytes not in `(ascii_lo, ascii_hi)` before entering the VM.
// Charges `EmitPrefilterPoll` only when scanning past the current byte (or resuming a multi-window scan), so
// immediate-hit restarts add zero redundant step polls.
RxComp.EmitPhaseFirstAscii(mut self) {
    self.em.Bind(self.phase_anchor_lbl)
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rsi, masm_x64.Mem.Plus(RegState, OffStateScanAt))
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rsi, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, self.exit_no_match)

    win_end := self.em.NewLabel()
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Mem.Plus(masm_x64.Gpr.Rsi, ScanWindowBytes))
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rdi, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.Be, win_end)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdi, RegLen)
    self.em.Bind(win_end)

    self.EmitLoadAsciiBitmap(self.plan.ascii_lo, self.plan.ascii_hi, masm_x64.Gpr.R8, masm_x64.Gpr.R9, masm_x64.Gpr.Rax)
    fa_loop := self.em.NewLabel()
    fa_inc := self.em.NewLabel()
    fa_hit := self.em.NewLabel()
    fa_miss := self.em.NewLabel()

    self.em.Bind(fa_loop)
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rsi, masm_x64.Gpr.Rdi)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, fa_miss)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rsi, masm_x64.Scale.S1, DispZero))
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 128)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, fa_inc)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.R8)
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 64)
    self.em.enc.CmovRR(masm_x64.Cond.Ae, masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.R9)
    self.em.enc.BtRR(masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.Rax)
    self.em.enc.JccRelax(masm_x64.Cond.B, fa_hit)
    self.em.Bind(fa_inc)
    self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rsi)
    self.em.enc.JmpRelax(fa_loop)

    self.em.Bind(fa_hit)
    self.em.enc.Lea(masm_x64.Width.W64, RegLoc, masm_x64.Mem.Indexed(masm_x64.Gpr.Rsi, masm_x64.Gpr.Rsi, masm_x64.Scale.S1, DispZero))
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStartLoc), RegLoc)
    self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStatePhase), PhaseNone)
    self.em.enc.JmpRelax(self.pc_labels[Cast[int](self.p.start)])

    self.em.Bind(fa_miss)
    fa_more := self.em.NewLabel()
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rdi, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.B, fa_more)
    self.em.enc.StepR(masm_x64.StepOp.Dec, masm_x64.Width.W64, RegBudget)
    self.em.enc.JmpRelax(self.exit_no_match)
    self.em.Bind(fa_more)
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateScanAt), masm_x64.Gpr.Rdi)
    self.EmitPrefilterPoll()
    self.em.enc.JmpRelax(self.phase_anchor_lbl)
}
