// Why: Orchestrates stepped graph building across a root function and its inlined callees inside one shared IR graph and arena.
// What: `InlineFrame`, `InlinePass[L, C, V]` (`New`, `SteppedPass`, `Builder`, `Deps`, `ConstRefs`, `Frames`, `Ledger`, `Marks`, `HandlerBlocks`, `BuildLiveness`).
// How: Holds root cleanup until every queued callee frame builds into its call-site entry block, copies each callee's per-bytecode liveness before dropping its temporary builder, merges `deps`/`const_refs`/ledger/marks, and runs one cross-frame unreachable-block and trivial-phi cleanup at the end.

import helios_ir
import layout
import oct_heap.word

/// One inlined frame descriptor: its code index, the function inlined, the closure called,
/// and the block the frame's code starts in.
export struct InlineFrame {
    /// The frame's code index in the compile's table.
    export code: u32
    /// The callee's function index.
    export fn_index: u32
    /// The closure node the inlined call called.
    export closure: helios_ir.NodeId
    /// The frame's entry block, which only its call's guarded block jumps to.
    export entry: helios_ir.BlockId
}

// The phases of an inlining build.
enum InlPhase {
    // The compiled function's build, up to its cleanup.
    Root
    Callees
    // The compiled function's cleanup, over every frame.
    Cleanup
    Done
}

// What the frames' builds leave: the calls still to build and their arguments, the running totals, and the facts
// of every frame built.
view struct InlFacts {
    queue: List[InlRequest]
    args: List[helios_ir.NodeId]
    total: u32
    next_code: u32
    frames: List[InlineFrame]
    ledger: List[BuildSiteLedger]
    marks: List[BuildMark]
    handlers: List[helios_ir.BlockId]
    // Each inlined frame's live sets, in code-index order: its instruction offsets (ascending) and one row of
    // register words before each.
    live: List[InlLive]
    live_pcs: List[u32]
    live_rows: List[u64]
}

// Where one inlined frame's live sets are in `InlFacts`: `n` instructions from `at`, `words` words a row.
struct InlLive {
    code: u32
    words: int
    at: int
    n: int
}

/// Graph building with inlining as a stepped pass: one unit is a unit of the compiled function's build or
/// cleanup (see `BuildPass`), or one callee's build.
export view struct InlinePass[L: BuildLowering + Plain, C: InlineCallees, V: ValidityCells + Plain] {
    arena: &Arena
    inner: L
    callees: &C
    cells: V
    limits: InlineLimits
    root_bytes: u32
    root: BuildPass[InlineLowering[L, C], V]
    facts: InlFacts
    next: int
    phase: InlPhase
}

/// The pass for the compiled function `fn_index`, whose builder `b` has entered its entry block (`EnterDefault`),
/// lowered by `inner` with inlining under `limits`, callees looked up in `callees`, cells `cells`, its build starting
/// at the bytecode block holding `start_pc` (as `BuildPass.New`); scratch in `a`.
export InlinePass[L, C, V].New(a: &Arena, b: Builder, inner: L, callees: &C, cells: V, limits: InlineLimits, fn_index: u32, start_pc: u32): InlinePass[L, C, V] from a, b, inner, callees, cells {
    var rb := b
    rb.SetFnIndex(fn_index)
    bytes := Trunc[u32](rb.input.rec.code.Len())
    caller := InlineCaller(depth: 0, fn_index: fn_index, self_level: 0, root_bytes: bytes, total: 0)
    lower := InlineLowering[L, C](inner: inner, callees: callees, limits: limits, caller: caller, next_code: 1, args: List[helios_ir.NodeId].New(a), inlined: false, reqs: List[InlRequest].New(a), req_args: List[helios_ir.NodeId].New(a))
    facts := InlFacts(
        queue: List[InlRequest].New(a),
        args: List[helios_ir.NodeId].New(a),
        total: 0,
        next_code: 1,
        frames: List[InlineFrame].New(a),
        ledger: List[BuildSiteLedger].New(a),
        marks: List[BuildMark].New(a),
        handlers: List[helios_ir.BlockId].New(a),
        live: List[InlLive].New(a),
        live_pcs: List[u32].New(a),
        live_rows: List[u64].New(a),
    )
    return InlinePass[L, C, V](
        arena: a,
        inner: inner,
        callees: callees,
        cells: cells,
        limits: limits,
        root_bytes: bytes,
        root: BuildPass.New(a, rb, lower, cells, start_pc),
        facts: facts,
        next: 0,
        phase: InlPhase.Root,
    )
}

impl[L: BuildLowering + Plain, C: InlineCallees, V: ValidityCells + Plain] SteppedPass for InlinePass[L, C, V] {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := budget
        for left > 0 {
            if self.phase == InlPhase.Done {
                return StepResult.Done
            }
            try self.Unit(g)
            left -= 1
        }
        return if self.phase == InlPhase.Done { StepResult.Done } else { StepResult.More }
    }
}

// One unit of work in the current phase.
InlinePass[L, C, V].Unit(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    match self.phase {
        .Root {
            // The compiled function's frame has no return block, so its build always reaches its cleanup.
            if self.root.phase == BldPhase.Unreachable {
                try self.facts.Gather(&self.root)
                self.phase = InlPhase.Callees
                return
            }
            try self.root.Unit(g)
        }
        .Callees {
            if self.next < self.facts.queue.Len() {
                try self.BuildCallee(g, self.next)
                self.next += 1
                return
            }
            self.phase = InlPhase.Cleanup
        }
        .Cleanup {
            if self.root.phase == BldPhase.Done {
                self.phase = InlPhase.Done
                return
            }
            try self.root.Unit(g)
        }
        .Done {}
    }
}

// Builds request `i`: the callee's builder enters the request's entry block with its registers given: `this`,
// the arguments passed for the declared parameters, `undefined` for a missing argument and for every local; the
// header cells are the closure, the argument count and `undefined` for `new_target` (`[[Call]]` only).
InlinePass[L, C, V].BuildCallee(mut self, g: mut helios_ir.Graph, i: int): layout.CompileError!void {
    r := self.facts.queue[i]
    c := self.callees.Callee(r.fn_index) else { fail BldBad() }
    var b := Builder.New(self.arena, CompileInput(rec: c.input.rec, profiles: c.input.profiles), r.frame)
    b.SetFnIndex(r.fn_index)
    b.SetSpectreMask(self.root.b.SpectreMask())
    b.SetDataCageMask(self.root.b.DataCageMask())
    try b.Enter(r.entry)
    undef := try g.AddImm(r.entry, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
    // OCT: the argument count is a `Word64` constant, matching the default entry's `Param`.
    argc := try g.AddImm(r.entry, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, u64(r.argc), helios_ir.NoInputs)
    b.SetHeader(r.callee, argc, undef)
    try b.InitReg(0, if r.this == helios_ir.NoNode { undef } else { r.this })
    var args := List[helios_ir.NodeId].New(self.arena)
    for k in 0..int(r.argc) {
        args.Push(self.facts.args[int(r.arg_at) + k]) else { fail BldOom() }
    }
    a := int(c.input.rec.param_count)
    for k in 0..a {
        // Missing arguments are `undefined` constants; extra ones remain in `args` for `arguments`.
        try b.InitReg(1 + k, if k < args.Len() { args[k] } else { undef })
    }
    for k in (1 + a)..b.RegCount() {
        try b.InitReg(k, undef)
    }
    caller := InlineCaller(depth: r.depth, fn_index: r.fn_index, self_level: r.self_level, root_bytes: self.root_bytes, total: self.facts.total)
    lower := InlineLowering[L, C](inner: self.inner, callees: self.callees, limits: self.limits, caller: caller, next_code: self.facts.next_code, args: args, inlined: true, reqs: List[InlRequest].New(self.arena), req_args: List[helios_ir.NodeId].New(self.arena))
    var p := BuildPass.New(self.arena, b, lower, self.cells, 0)
    _ = try RunStepped(mut p, g, DefaultStepBudget)
    self.facts.frames.Push(InlineFrame(code: r.code, fn_index: r.fn_index, closure: r.callee, entry: r.entry)) else { fail BldOom() }
    try self.facts.Gather(&p)
    // Cleanup runs once over every frame: the compiled function's trivial-phi sweep takes this frame's phis.
    for n in p.b.phis.Items() {
        self.root.b.phis.Push(n) else { fail BldOom() }
    }
    // The callee's deps join the compiled function's, including its no-debug cell, so setting a
    // breakpoint in it invalidates this code.
    for d in p.b.deps.Items() {
        try self.root.b.AddDep(d)
    }
    for cr in p.b.const_refs.Items() {
        try self.root.b.AddConstRef(cr)
    }
    if c.no_debug != BuildNoCell {
        try self.root.b.AddDep(Assumption(cluster: true, cell: c.no_debug))
    }
}

// Gathers the facts of finished build `p`: its requests and their arguments join the queue, its totals become the
// compile's, and its ledger, marks and handlers join the compile's.
InlFacts.Gather[L: BuildLowering + Plain, C: InlineCallees, V: ValidityCells](mut self, p: &BuildPass[InlineLowering[L, C], V]): layout.CompileError!void {
    // Request arguments are re-based onto the queue's argument list.
    base := Trunc[u32](self.args.Len())
    for n in p.lower.req_args.Items() {
        self.args.Push(n) else { fail BldOom() }
    }
    for r in p.lower.reqs.Items() {
        var q := r
        q.arg_at += base
        self.queue.Push(q) else { fail BldOom() }
    }
    self.total = p.lower.caller.total
    self.next_code = p.lower.next_code
    b := &p.b
    for e in b.cfg.Ledger() {
        self.ledger.Push(e) else { fail BldOom() }
    }
    for m in b.marks.Items() {
        self.marks.Push(m) else { fail BldOom() }
    }
    for h in b.handlers.Items() {
        self.handlers.Push(h) else { fail BldOom() }
    }
    if p.lower.inlined {
        try self.KeepLiveness(b)
    }
}

// Copies the live set before every instruction of inlined frame `b` out of its prepass's live table
// so post-build checks can read them after `b` is gone.
InlFacts.KeepLiveness(mut self, b: &Builder): layout.CompileError!void {
    cfg := &b.cfg
    w := cfg.Words()
    at := self.live_pcs.Len()
    for t in 0..cfg.BlockCount() {
        bt := Trunc[u32](t)
        for k, pc in cfg.Pcs(bt) {
            self.live_pcs.Push(pc) else { fail BldOom() }
            for x in cfg.LiveRow(bt, k) {
                self.live_rows.Push(x) else { fail BldOom() }
            }
        }
    }
    live := InlLive(code: b.frame.code, words: w, at: at, n: self.live_pcs.Len() - at)
    self.live.Push(live) else { fail BldOom() }
}

// The kept live sets of inlined code index `code`, or none.
InlFacts.LiveOf(&self, code: u32): ?InlLive {
    if code == 0 || int(code) > self.live.Len() || self.live[int(code) - 1].code != code {
        return none
    }
    return some(self.live[int(code) - 1])
}

// ---- Merged build facts across all frames ----

/// The compiled function's builder. Its `Deps()` hold the compile's assumptions; its ledger, marks,
/// handler blocks and liveness are code index 0's alone. Callers needing cross-frame facts should read the
/// pass's merged accessors and `BuildLiveness` impl below.
export InlinePass[L, C, V].Builder(&self): &Builder from self {
    return &self.root.b
}

/// The assumptions every frame used, each once: the code object's `deps`.
export InlinePass[L, C, V].Deps(&self): []Assumption from self {
    return self.root.b.Deps()
}

/// The public cage indices embedded as `ConstIndex32` across every frame.
export InlinePass[L, C, V].ConstRefs(&self): []u32 from self {
    return self.root.b.ConstRefs()
}

/// The inlined frames, in code-index order.
export InlinePass[L, C, V].Frames(&self): []InlineFrame from self {
    return self.facts.frames.Items()
}

/// The ledger words every frame's build read, sorted by code index, then offset.
export InlinePass[L, C, V].Ledger(&self): []BuildSiteLedger from self {
    return self.facts.ledger.Items()
}

/// Where each lowered bytecode's nodes begin, in every frame.
export InlinePass[L, C, V].Marks(&self): []BuildMark from self {
    return self.facts.marks.Items()
}

/// The handler blocks every frame reached.
export InlinePass[L, C, V].HandlerBlocks(&self): []helios_ir.BlockId from self {
    return self.facts.handlers.Items()
}

impl[L: BuildLowering + Plain, C: InlineCallees, V: ValidityCells + Plain] BuildLiveness for InlinePass[L, C, V] {
    LiveWords(&self, code: u32): int {
        if code == 0 {
            return self.root.b.LiveWords(0)
        }
        l := self.facts.LiveOf(code) else { return 0 }
        return l.words
    }

    LiveBefore(&self, code: u32, pc: u32, out: mut []u64): layout.CompileError!bool {
        if code == 0 {
            return try self.root.b.LiveBefore(0, pc, out)
        }
        l := self.facts.LiveOf(code) else { return false }
        if out.Len() != l.words {
            fail BldBad()
        }
        // The instruction at `pc`, by binary search over the frame's ascending offsets.
        pcs := self.facts.live_pcs.Items()[l.at..l.at + l.n]
        var lo := 0
        var hi := pcs.Len()
        for lo < hi {
            mid := lo + (hi - lo) / 2
            if pcs[mid] < pc {
                lo = mid + 1
            } else {
                hi = mid
            }
        }
        if lo == pcs.Len() || pcs[lo] != pc {
            fail BldBad()
        }
        row := (l.at + lo) * l.words
        for j in 0..l.words {
            out[j] = self.facts.live_rows[row + j]
        }
        return true
    }
}
