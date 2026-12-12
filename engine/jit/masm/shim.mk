// Why: Generated code calls fixed runtime shims and shared stubs by table slot and relies on frozen effect flags to decide when exit records and sentinel checks are required.
// What: `ShimId`, `ShimCount`, `ShimEffects`, `ShimId.Slot`, `ShimId.Effects`, `ShimEffects.NeedsExitRecord`, `InterruptContinue`, `InterruptStep`, `ShimShadowBytes`, `ShimArgCount`, `ShimArg`, `SharedStubId`, and `SharedStubId.Id`.
// How: Assigns each `ShimId` (`0..15`) its table slot and `ShimEffects` (`may_collect`, `may_throw`, `may_run_script`) so call macros emit exit records and `EXC`/`TERM` checks uniformly.

/// A shim of the engine: its tag is its slot in the region's shim table. Frozen: new ids append.
export enum ShimId: u8 {
    /// 0. The interrupt shim of `limit_slow`: copies `stack_limit` back to `native_limit`, takes the
    /// interrupt bits and handles them; answers `InterruptContinue`, `InterruptStep` or a sentinel. It may run
    /// script: a host interrupt's function runs inside the agent at the poll.
    Interrupt
    /// 1. The stack RangeError of `limit_slow`: answers `EXC` (or `TERM`), never a value.
    StackRangeError
    /// 2. The depth RangeError of `depth_slow`: answers `EXC` (or `TERM`), never a value.
    DepthRangeError
    /// 3. The frame-push slow path of a JS call: argument 1 is the needed `vm_sp`; commits the VM
    /// stack's next blocks and raises `vm_limit` until that `vm_sp` is under it, answering 0, or `EXC` at the
    /// reservation's end.
    FramePush
    /// 4. The tier check of an invocation or back-edge budget gone negative.
    /// A refusal can return a sentinel.
    TierCheck
    /// 5. The barrier slow path: never collects, so no exit record and no stack map.
    BarrierSlow
    /// 6. The allocation slow path: a collecting allocation.
    AllocSlow
    /// 7. The generic-op dispatch shim: argument 1 the op id, argument 2 the bytecode
    /// offset; the shim reads its operands from the bytecode and the Lumen frame and writes its result to its cell.
    GenericOp
    /// 8. Validation of an `UNVALIDATED` dependency byte, called by `dep_slow`.
    Validate
    /// 9. The OSR lookup of a back-edge whose budget ran out.
    OsrLookup
    /// 10. The exit shim of an exit stub: writes the Lumen frames from the save area.
    Exit
    /// 11. `ResumeBaseline`: runs the rebuilt frames in the baseline.
    ResumeBaseline
    /// 12. `RunRay`: the `EnterRay` adapter's call, which runs a Ray-kind callee.
    RunRay
    /// 13. `CallNative`: the `EnterNative` adapter's call, a builtin, host, bound or proxy callee.
    CallNative
    /// 14. The IC miss shim.
    IcMiss
    /// 15. The IC interpret shim.
    IcInterpret
}

/// The number of shim ids, the shim table's length.
export const ShimCount: int = 16

/// What a shim may do, as read by the call macros. A shim that may run script may collect and
/// throw, and one that may throw may collect (an exception allocates and a walk reads the exit record), so the
/// exit record precedes every call that may throw too.
export struct ShimEffects {
    /// It may reach a safepoint: the exit-record stores precede the call.
    export may_collect: bool
    /// It may answer a sentinel: the sentinel test follows the call.
    export may_throw: bool
    /// It may run script (and so collect and throw).
    export may_run_script: bool
}

/// The shim's slot in the region's shim table, the `ShimSlot` site's argument. O(1).
export ShimId.Slot(self): u32 {
    return u32(u8(self))
}

/// The shim's declared effects, frozen with the ids. O(1).
export ShimId.Effects(self): ShimEffects {
    return match self {
        .BarrierSlow { CallEffNone }
        .Validate | .OsrLookup | .Exit { CallEffCollects }
        .StackRangeError | .DepthRangeError | .FramePush | .TierCheck | .AllocSlow { CallEffThrows }
        _ { CallEffRunsScript }
    }
}

// The four rows of the effects table.
const CallEffNone: ShimEffects = ShimEffects(may_collect: false, may_throw: false, may_run_script: false)
const CallEffCollects: ShimEffects = ShimEffects(may_collect: true, may_throw: false, may_run_script: false)
const CallEffThrows: ShimEffects = ShimEffects(may_collect: true, may_throw: true, may_run_script: false)
const CallEffRunsScript: ShimEffects = ShimEffects(may_collect: true, may_throw: true, may_run_script: true)

/// True when the call needs the exit-record stores before it: it may collect or run script.
export ShimEffects.NeedsExitRecord(&self): bool {
    return self.may_collect || self.may_run_script
}

/// The interrupt shim's answer when the prologue goes on (`limit_slow` then checks `stack_limit`).
export const InterruptContinue: i32 = 0

/// The interrupt shim's answer when it handled `STEP` by flooding this function's debug copy with one-shot
/// `Break`s: the slow path exits in place to Ray at offset 0.
export const InterruptStep: i32 = 1

/// The bytes of Win64 shadow space above the return address of every call to Mk (CT2.6, J12). Frames reserve
/// them under SysV too, so every frame layout and fixed-slot offset is identical on both ABIs.
export const ShimShadowBytes: int = 32

/// The number of argument registers a shim call passes (Win64). Argument 0 is `cx`, which the macro
/// loads.
export const ShimArgCount: int = 4

/// The C calling convention generated code uses for every call to Mk (CT2 route 2, 12-jit.md 3.8). A frame
/// carries one; `oct_jit.rt` chooses the host's for live code, and Win64 is the default of every emitter.
export enum ShimAbi: u8 {
    /// Microsoft x64: arguments rcx, rdx, r8, r9, then the stack above 32 bytes of shadow space.
    Win64
    /// System V AMD64: arguments rdi, rsi, rdx, rcx, r8, r9; rsi and rdi are caller-saved.
    SysV
}

/// Argument register i of a Win64 shim call, 0 to 3: rcx, rdx, r8, r9 (CT2 route 2); none past 3.
export ShimArg(i: int): ?Gpr {
    return ShimArgFor(ShimAbi.Win64, i)
}

/// Argument register i of a shim call under `abi` (CT2 route 2): Win64 rcx, rdx, r8, r9 (none past 3, the fifth
/// goes to `[rsp + ShimShadowBytes]`); SysV rdi, rsi, rdx, rcx, r8, r9 (none past 5). O(1).
export ShimArgFor(abi: ShimAbi, i: int): ?Gpr {
    if abi == ShimAbi.Win64 {
        return match i {
            0 { some(Gpr.Rcx) }
            1 { some(Gpr.Rdx) }
            2 { some(Gpr.R8) }
            3 { some(Gpr.R9) }
            _ { none }
        }
    }
    return match i {
        0 { some(Gpr.Rdi) }
        1 { some(Gpr.Rsi) }
        2 { some(Gpr.Rdx) }
        3 { some(Gpr.Rcx) }
        4 { some(Gpr.R8) }
        5 { some(Gpr.R9) }
        _ { none }
    }
}

// ShimArg0 is argument 0's register, the `cx` the call macro loads: rcx (Win64) or rdi (SysV).
ShimArg0(abi: ShimAbi): Gpr {
    return if abi == ShimAbi.Win64 { Gpr.Rcx } else { Gpr.Rdi }
}

/// A shared stub of the cluster's `SharedStubs` code object that generated code reaches by a `SharedStub(id)` site:
/// its tag is the site's id.
export enum SharedStubId: u8 {
    /// 0. The `EnterRay` adapter: runs a Ray-kind callee through `RunRay`.
    EnterRay
    /// 1. The `EnterNative` adapter: runs a builtin, host, bound or proxy callee through `CallNative`.
    EnterNative
}

/// The stub's id, the `SharedStub` site's argument. O(1).
export SharedStubId.Id(self): u32 {
    return u32(u8(self))
}
