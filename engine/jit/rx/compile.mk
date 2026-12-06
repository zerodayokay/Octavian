// Why: Compiling validated regex programs into self-contained, position-independent x86-64 code requires entry/resume dispatch, SIMD prefilter loops, and coordinated bytecode lowering.
// What: `Compile` (plus internal `RxComp`, `YieldStub`, `CompileInner`, `RxComp.EmitEntryDispatch`, and `RxComp.EmitPrefilters`).
// How: Validates the program with `ValidateProgram`, emits prologue/state checks and `PhaseRequired`/`PhasePrefix` SIMD prefilters, lowers bytecode instructions and subroutines, and finalizes via `RxEmitter.Finish`.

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
/// Returns `CompileError` (`Unsupported`, `Limit`, or `Internal`) without panicking on any input.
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
    enter_attempt_lbl := em.NewLabel()

    var c := RxComp(
        a: &scratch,
        p: p,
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

    // Resume path: check active phase (1=Required, 2=Prefix, 0=VM pc).
    self.em.enc.MovRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Mem.Plus(RegState, OffStatePhase))
    if self.p.analysis.required.IsSome() {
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
    if self.p.analysis.required.IsSome() {
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLoc)
        self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rax, 1)
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateScanAt), masm_x64.Gpr.Rax)
        self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStatePhase), PhaseRequired)
        self.em.enc.JmpRelax(self.phase_req_lbl)
    } else {
        self.em.enc.JmpRelax(self.enter_attempt_lbl)
    }
}

// Emits `Enter` (either PhasePrefix or direct VM start) and any `PhaseRequired` / `PhasePrefix` prefilter loops.
RxComp.EmitPrefilters(mut self): InternalCompileError!void {
    has_pfx := self.p.analysis.prefix.Len() > 0 && !self.p.analysis.anchored_start

    self.em.Bind(self.enter_attempt_lbl)
    if has_pfx {
        direct := self.em.NewLabel()
        self.em.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), 0)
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
    }
    self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStatePhase), PhaseNone)
    self.em.enc.JmpRelax(self.pc_labels[Cast[int](self.p.start)])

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
