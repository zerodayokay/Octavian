// Why: exiting Ray's frame loop to Env requires a compact descriptor of the suspended
// frame and a matching resume state when returning control to Ray.
// What: EnvExit, FrameImage, CodeOf, SuspendReturnFp, and Resume.
// How: identifies the frame's trusted bytecode slice via CodeTable and records the next
// pc and any pending exception word for RunIn to continue execution.

import oct_front.lumen
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word

/// Where Ray's loop left a frame for an op that needs the environment: the frame at `fp`, the instruction at `pc` of
/// its code (its first byte, a Wide or ExtraWide prefix included).
export struct EnvExit {
    export fp: u64
    export pc: u32
}

/// The verified image of the frame at `fp`'s function (frame cell 1), the one read of a function's code (LB7); none
/// for a function with no verified code, which only a corrupt frame names.
export FrameImage(ct: &trusted.CodeTable, vs: &stack.VmStack, fp: u64): ?trusted.TrustedImage from ct {
    return ct.States().Verified(stack.DecodeFrameFnIndex(vs.ReadFrameCell(fp, stack.CellCodeRecord)))
}

/// The code array of a verified image's bytes, which run on past it (the frame loop's `code`; the verifier bounds
/// every jump and operand by the code section, LV2).
export CodeOf(bytes: []u8): []u8 from bytes {
    // INVARIANT LB7: the verifier passed these bytes, and ReadImage, which it reads them through,
    // refuses an image shorter than its header, so the code starts at ImageCodeOffset inside them.
    return bytes[lumen.ImageCodeOffset..]
}

/// Sentinel `Resume.fp` indicating that `Perform` already popped the active root frame (e.g., generator `Yield` /
/// `Await` / `AsyncReturn` / `AsyncThrow`) and `RunIn` / `RunInEnv` must immediately return `Resume.raise`.
export const SuspendReturnFp: u64 = 0xFFFF_FFFF_FFFF_FFFF

/// What the environment does after performing an op Ray left to it: resume the frame at `fp` from `pc`, or, when
/// `raise` is EXC or TERM (with `cx.pending` set for EXC), raise it at `pc` in that frame, so its handlers are
/// searched from the op that threw (03 2.5). `raise` is Undefined for a plain resume.
export struct Resume {
    export fp: u64
    export pc: u32
    export raise: word.Value
}
