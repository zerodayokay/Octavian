// Why: Error.prototype.stack, uncaught error reporting, and debugger backtraces walk
// the VM stack to collect active function indexes and bytecode offsets.
// What: FramePc, NoPc, NoSkip, WalkFrames, and WalkStack.
// How: reads cx.lumen_pc for the innermost frame, threads each caller's pc via cell 2
// down the cell-0 frame chain without allocating, and skips runtime scope and marker frames.

import oct_heap.cx
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word

/// One logical frame. A native function has no bytecode PC. Optimized
/// JS frames can have a PC even when the GC scans only their arguments.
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
const WalkedBytes: u64 = stack.NativeMarkerCells * stack.VmStackCellBytes

// Keep the raw walk, debugger and Error traces on the same K5 checks.
// Advancing before yielding also guarantees progress on hidden frames.
struct FrameCursor {
    upper: u64
    fp: u64
    pc: u32
    skip: u32
    suspended: bool
    frame_size: u64
}

FrameCursor.New(c: &cx.Cx, vs: &stack.VmStack, skip: u32): FrameCursor {
    top := if c.vm_sp < vs.CommittedBytes() { c.vm_sp } else { vs.CommittedBytes() }
    return FrameCursor(upper: top, fp: c.lumen_fp, pc: c.lumen_pc, skip: skip, suspended: false, frame_size: 0)
}

FrameCursor.Next(mut self, vs: &stack.VmStack, code: ?&trusted.CodeTable): ?FrameEntry {
    for self.fp < self.upper && self.upper - self.fp >= WalkedBytes {
        fp := self.fp
        prev := vs.ReadFrameCell(fp, stack.CellCallerVmSp)
        self.frame_size = self.upper - fp
        self.upper = fp
        self.fp = prev
        cell1 := vs.ReadFrameCell(fp, stack.CellCodeRecord)
        if stack.IsNativeMarkerCell(cell1) {
            // A marker's return state is a native entry, never a JS PC.
            continue
        }
        here := self.pc
        state := vs.ReadFrameCell(fp, stack.CellReturnState)
        self.pc = Trunc[u32](state)
        hidden := self.suspended
        self.suspended = (state & stack.ReturnOsrCopy) != 0
        idx := stack.DecodeFrameFnIndex(cell1)
        if hidden || idx == self.skip {
            continue
        }
        var pc := here
        if stack.IsArgsOnlyCell(cell1) {
            // Helios keeps args-only set until it materializes registers.
            // Only a verified JS function has a corresponding source map.
            pc = NoPc
            if ct := code {
                if ct.States().Verified(idx).IsSome() {
                    pc = here
                }
            }
        }
        return some(FrameEntry(fn_index: idx, pc: pc, fp: fp))
    }
    return none
}

FrameCursor.Collect(mut self, vs: &stack.VmStack, code: ?&trusted.CodeTable, out: mut []FramePc): int {
    var n := 0
    for n < out.Len() {
        frame := self.Next(vs, code) else { break }
        out[n] = FramePc(fn_index: frame.fn_index, pc: frame.pc)
        n += 1
    }
    return n
}

/// Walk without a function table, innermost first. Skip markers, the
/// supplied runtime scope and dormant OSR frames, even on a short walk.
export WalkFrames(c: &cx.Cx, vs: &stack.VmStack, skip: u32, out: mut []FramePc): int {
    var cursor := FrameCursor.New(c, vs, skip)
    return cursor.Collect(vs, none, out)
}

/// Walk the active agent, resolving the PC of optimized JS callers.
export WalkStack(env: &Env, out: mut []FramePc): int {
    var cursor := FrameCursor.New(&*env.s.agent_cx, &*env.vs, env.natives.ScopeIndex())
    return cursor.Collect(&*env.vs, some(&*env.code), out)
}

/// Walk below the specified constructor for Error.captureStackTrace.
/// Match the actual closure, even for different instances sharing the
/// same code. A synthetic frame without a callee can use the function id.
/// Search until the stack ends. Only the retained trace has a size limit.
export WalkStackBelow(
    env: &Env, self_fp: u64, opt: word.Value, opt_index: ?u32, out: mut []FramePc,
): int {
    var cursor := FrameCursor.New(&*env.s.agent_cx, &*env.vs, env.natives.ScopeIndex())
    vs := &*env.vs
    ct := some(&*env.code)
    for {
        entry := cursor.Next(vs, ct) else { return 0 }
        if word.IsUndefined(opt) {
            if entry.fp != self_fp {
                if out.Len() == 0 { return 0 }
                out[0] = FramePc(fn_index: entry.fn_index, pc: entry.pc)
                return 1 + cursor.Collect(vs, ct, mut out[1..out.Len()])
            }
            break
        }
        callee := if cursor.frame_size >= stack.LumenHeaderFixedCells * stack.VmStackCellBytes {
            vs.ReadFrameCell(entry.fp, stack.CellCallee)
        } else {
            word.Undefined
        }
        if word.IsObject(callee) {
            if callee == opt { break }
        } else if want := opt_index {
            if entry.fn_index == want { break }
        }
    }
    return cursor.Collect(vs, ct, out)
}

/// Record exact VM stack bases as well for debugger inspection.
export WalkStackWithFp(env: &Env, out: mut []FrameEntry): int {
    var cursor := FrameCursor.New(&*env.s.agent_cx, &*env.vs, env.natives.ScopeIndex())
    var n := 0
    for n < out.Len() {
        out[n] = cursor.Next(&*env.vs, some(&*env.code)) else { break }
        n += 1
    }
    return n
}
