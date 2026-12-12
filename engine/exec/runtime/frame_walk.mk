// Why: Error.prototype.stack, uncaught error reporting, and debugger backtraces walk
// the VM stack to collect active function indexes and bytecode offsets.
// What: FramePc, NoPc, NoSkip, WalkFrames, and WalkStack.
// How: reads cx.lumen_pc for the innermost frame, threads each caller's pc via cell 2
// down the cell-0 frame chain without allocating, and skips runtime scope and marker frames.

import oct_heap.cx
import oct_heap.stack

/// One walked frame: its function index (CT8.1) and the bytecode offset it is suspended at, NoPc for a frame that
/// has none: a native-kind frame (its args-only bit is set for its whole life, CT1.1), or a Ray frame whose prologue
/// has not run.
export struct FramePc {
    export fn_index: u32
    export pc: u32
}

/// One walked frame with its exact VM stack frame pointer (`fp`), used by debugger stack inspection (`O13`).
export struct FrameEntry {
    export fn_index: u32
    export pc: u32
    export fp: u64
}

/// The pc of a frame that runs no bytecode.
export const NoPc: u32 = 0xFFFF_FFFF

/// The `skip` of a walk that reports every frame.
export const NoSkip: u32 = 0xFFFF_FFFF

// The cells a walk reads of a record: 0 to 2, the three a native marker frame has (CT1.2).
const WalkedBytes: u64 = stack.NativeMarkerCells * 8

/// Walks the agent's VM stack innermost first into `out` and returns how many frames it wrote: at most `out.Len()`,
/// fewer when the chain ends or breaks. Frames of function `skip` (the runtime scope frame) and native
/// marker frames (CT1.2) are passed over, keeping the pc they hand down. Allocates nothing.
export WalkFrames(c: &cx.Cx, vs: &stack.VmStack, skip: u32, out: mut []FramePc): int {
    if c.vm_sp == 0 {
        return 0
    }
    var upper := if c.vm_sp < vs.CommittedBytes() { c.vm_sp } else { vs.CommittedBytes() }
    var fp := c.lumen_fp
    var pc := c.lumen_pc
    var n: int = 0
    for n < out.Len() {
        // K5: the record's cells lie below the record above it, inside the committed stack.
        if fp >= upper || upper - fp < WalkedBytes {
            break
        }
        cell1 := vs.ReadFrameCell(fp, stack.CellCodeRecord)
        // A marker's cell 2 is an entry record's address, no pc: the pc passes it by (K8: L4's generated callers).
        if !stack.IsNativeMarkerCell(cell1) {
            here := pc
            pc = Trunc[u32](vs.ReadFrameCell(fp, stack.CellReturnState))
            idx := stack.DecodeFrameFnIndex(cell1)
            if idx != skip {
                out[n] = FramePc(fn_index: idx, pc: if stack.IsArgsOnlyCell(cell1) { NoPc } else { here })
                n += 1
            }
        }
        if fp == 0 {
            break
        }
        prev := vs.ReadFrameCell(fp, stack.CellCallerVmSp)
        // K5: stop unless cell0(f) < f, so the walk ends on every chain.
        if prev >= fp {
            break
        }
        upper = fp
        fp = prev
    }
    return n
}

/// WalkFrames over `env`'s agent, the runtime scope frame passed over.
export WalkStack(env: &Env, out: mut []FramePc): int {
    return WalkFrames(&*env.s.agent_cx, &*env.vs, ScopeFrameIndex(env), out)
}

/// Like `WalkFrames`, also recording each yielded frame's exact VM stack base `fp` (`O13`).
export WalkFramesWithFp(c: &cx.Cx, vs: &stack.VmStack, skip: u32, out: mut []FrameEntry): int {
    if c.vm_sp == 0 {
        return 0
    }
    var upper := if c.vm_sp < vs.CommittedBytes() { c.vm_sp } else { vs.CommittedBytes() }
    var fp := c.lumen_fp
    var pc := c.lumen_pc
    var n: int = 0
    for n < out.Len() {
        if fp >= upper || upper - fp < WalkedBytes {
            break
        }
        cell1 := vs.ReadFrameCell(fp, stack.CellCodeRecord)
        if !stack.IsNativeMarkerCell(cell1) {
            here := pc
            pc = Trunc[u32](vs.ReadFrameCell(fp, stack.CellReturnState))
            idx := stack.DecodeFrameFnIndex(cell1)
            if idx != skip {
                out[n] = FrameEntry(
                    fn_index: idx,
                    pc: if stack.IsArgsOnlyCell(cell1) { NoPc } else { here },
                    fp: fp,
                )
                n += 1
            }
        }
        if fp == 0 {
            break
        }
        prev := vs.ReadFrameCell(fp, stack.CellCallerVmSp)
        if prev >= fp {
            break
        }
        upper = fp
        fp = prev
    }
    return n
}

/// WalkFramesWithFp over `env`'s agent, skipping the runtime scope frame (`O13`).
export WalkStackWithFp(env: &Env, out: mut []FrameEntry): int {
    return WalkFramesWithFp(&*env.s.agent_cx, &*env.vs, ScopeFrameIndex(env), out)
}

// The function index of the runtime scope frame, which is no call of a function, so a walk skips it.
ScopeFrameIndex(env: &Env): u32 {
    return env.natives.ScopeIndex()
}
