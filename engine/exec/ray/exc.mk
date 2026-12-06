// Why: Walks Lumen exception tables during Ray sentinel unwinding to locate matching `catch`/`finally` handlers.
// What: `HandlerAt` and internal `Unwind`.
// How: Called only on the abrupt `EXC`/`TERM` path so normal returns pay zero cost; searches exception ranges in innermost-first order on `EXC`, pops frames down to `base`, and restores `cx.realm` and depth.

import oct_base.bits
import oct_front.lumen
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import runtime

struct Resume {
    fp: u64
    pc: u32
}

// Throw handling for a sentinel raised in the frame at `fp` at offset `at`, when Run knows
// it, `term` telling TERM from EXC. Returns the frame and handler to resume at, or none once `base` is popped (Run
// then returns the sentinel). `cx.pending` is left as it is: the handler's GetPending takes it. `at` is
// the frame loop's abrupt-exit offset, or Run's own error's; none only where Run raised an error it has no offset for.
Unwind(h: mut roots.Heap, vs: &stack.VmStack, ct: &trusted.CodeTable, fp: u64, base: u64, term: bool, at: ?u32): ?Resume {
    var f := fp
    var p := at
    for {
        // 1. On EXC, the first entry of the frame's table whose range holds p, catch or finally; on TERM none.
        if !term {
            if q := p {
                if handler := HandlerIn(ct, vs, f, q) {
                    // 2. A match: jump to the handler, whose GetPending takes `cx.pending`.
                    return some(Resume(fp: f, pc: handler))
                }
            }
        }
        // 3. No match: pop the frame (restoring `cx.realm` and the depth) and repeat at the caller's call
        // instruction, the popped frame's cell 2; once `base` is popped, Run returns the sentinel.
        call_pc := vs.ReadFrameCell(f, stack.CellReturnState)
        prev := runtime.PopFrame(h.CxMut(), vs, f)
        // `<=`: a cell-0 chain that skips `base`, which only a corrupt frame gives, still ends here (RunWith).
        if f <= base {
            return none
        }
        f = prev
        p = some(Trunc[u32](call_pc))
    }
}

// The handler of the frame at `fp` whose range holds `p`, if its function has a verified image (a frame with none,
// which only a corrupt frame names, has no handler).
HandlerIn(ct: &trusted.CodeTable, vs: &stack.VmStack, fp: u64, p: u32): ?u32 {
    img := runtime.FrameImage(ct, vs, fp) else {
        return none
    }
    return HandlerAt(img.Bytes(), p)
}

/// The handler offset of the first entry of image `img`'s exception table whose half-open range holds `p`, catch and
/// finally alike: the table is innermost first, so the first match is the innermost. O(k) in
/// the function's `try` count. None when no entry holds `p`, or for a directory or entry outside `img`, which only a
/// corrupt image has (the verifier passed the image, so G1's checked reads are the whole cost).
export HandlerAt(img: []u8, p: u32): ?u32 {
    dir := lumen.ImageDirOffset + 8 * lumen.ImageSecHandlers
    off := bits.ReadU32LE(img, dir) else {
        return none
    }
    count := bits.ReadU32LE(img, dir + 4) else {
        return none
    }
    var e := Cast[int](off)
    for _ in 0..Cast[int](count) {
        start := bits.ReadU32LE(img, e) else {
            return none
        }
        end := bits.ReadU32LE(img, e + 4) else {
            return none
        }
        if start <= p && p < end {
            return bits.ReadU32LE(img, e + 8)
        }
        e += lumen.ImageHandlerBytes
    }
    return none
}
