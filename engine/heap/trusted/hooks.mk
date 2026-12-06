// Why: lower engine layers need upward callbacks for interrupts, Ray execution, verification, checks, coverage, and publishing without importing higher layers.
// What: InterruptHooks, NoInterruptHooks, ExecHooks, NoExecHooks, HooksBlock, NoCoverage, and NewHooksBlock.
// How: lives in trusted so InterruptHooks and ExecHooks can pass the linear Agent view minted only inside the trusted perimeter, while Cx.hooks points to the cluster's single HooksBlock.

import cx
import word

// The cluster's hooks block. It is declared here, not in `oct_heap.cx`,
// because its interrupt and Ray entries receive the agent's views (`Agent`), which only this perimeter module mints.

/// The interrupt slot of the hooks block: Ray's and the builtins'
/// polls call `handle` when the agent's poke record has a bit pending. `octavian` fills it with
/// `oct_exec.agents.HandleAtPoll` at cluster creation. The handler returns `word.Term` when `TERM` was
/// taken or the agent's sticky terminate bit is set, `word.Exc` when a bit's handling threw (a host interrupt
/// callback's exception), and any other word to go on.
export struct InterruptHooks {
    /// Opaque cluster context word passed as the first argument to `handle`.
    export ctx: uint
    /// `HandleInterrupts` for a poll inside a job: CT11.7's take, then the bits in 16.1's priority order, through the
    /// agent's views (the Cx, the poke record, the tail and the counts).
    export handle: ?fn(uint, Agent): word.Value
}

/// Interrupt hooks with no handler installed.
export const NoInterruptHooks: InterruptHooks = InterruptHooks(ctx: 0, handle: none)

/// Calls the installed interrupt handler on the agent's views; with none installed the poll goes on and the bits
/// stay pending.
export InterruptHooks.Invoke(&self, a: Agent): word.Value {
    if f := self.handle {
        return f(self.ctx, a)
    }
    return word.Undefined
}

/// The execution layer's upward hooks, filled by octavian at cluster creation.
export struct ExecHooks {
    /// Opaque cluster context word passed as the first argument to every execution hook.
    export ctx: uint
    /// Ray's entry: runs the Lumen frame a caller pushed at VM-stack offset `base` (the third
    /// argument) from bytecode offset `pc` (the fourth) and returns its value word or a sentinel (CT9.1). `Call`,
    /// `Construct` and the builtins reach a Ray-kind function entry through it; octavian fills it with oct_exec.ray's
    /// Run over the agent's VM stack and the cluster's code table, and the checking bins with another dispatch
    /// shape or the fallback-only arms. It receives the agent's views, so its polls reach the poke
    /// record.
    export run_ray: ?fn(uint, Agent, u64, u32): word.Value
}

/// Execution hooks with no entry installed.
export const NoExecHooks: ExecHooks = ExecHooks(ctx: 0, run_ray: none)

/// Runs the frame at `base` from `pc` through the installed Ray entry; none when no entry is installed.
export ExecHooks.CallRay(&self, a: Agent, base: u64, pc: u32): ?word.Value {
    if f := self.run_ray {
        return some(f(self.ctx, a, base, pc))
    }
    return none
}

/// Cluster-wide hooks block in trusted space pointed to by Cx.hooks.
export struct HooksBlock {
    /// Heap and GC upward hooks filled by octavian and oct_capi.
    export heap: cx.HeapHooks
    /// Verifier upward hooks filled by octavian.
    export verify: cx.VerifyHooks
    /// The interrupt poll's handler, filled by octavian.
    export interrupt: InterruptHooks
    /// The checking roots' word, 0 in shipping octavian, or the trusted-space address of
    /// the roots' `ChecksHooks` record in checking builds.
    export checks: uint
    /// Trusted-space address of the semantic coverage table `Cov` stores into, `NoCoverage` outside
    /// `octavian_fuzz`.
    export coverage: uint
    /// Execution upward hooks filled by octavian, Ray's entry among them.
    export exec: ExecHooks
    /// Cluster-wide publish upward hook filled by octavian for `TagPublicRef`.
    export publish: cx.PublishHooks
}

/// The hooks block's `coverage` field with no table installed: `Cov` stores nothing.
export const NoCoverage: uint = 0

/// Returns an empty HooksBlock with all hook slots unset and opaque addresses zeroed.
export NewHooksBlock(): HooksBlock {
    return HooksBlock(
        heap: cx.HeapHooks(
            ctx: 0,
            on_index_block: none,
            run_helpers: none,
            retire_code: none,
            trace_c_host: none,
            describe_cell: none,
        ),
        verify: cx.NoVerifyHooks,
        interrupt: NoInterruptHooks,
        checks: 0,
        coverage: NoCoverage,
        exec: NoExecHooks,
        publish: cx.NoPublishHooks,
    )
}
