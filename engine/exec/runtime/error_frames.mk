// Why: Engine throws and constructed Error objects must both retain
// the throwing frames after unwinding. Reporting an error on an exhausted
// stack cannot reserve another VM frame or recursively throw.
// What: Private Error data, compact capture and frame decoding.
// How: Walk once, store shallow traces inline and build an exactly sized
// int32 array directly for long traces. Heap allocation requests collection
// but cannot run one here. No script, safepoint, or ThrowIn on this path.

import oct_base.bits
import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.exotic
import oct_platform.vm

// An Error cell's [[ErrorData]] (cell.mk's Error row: OffErrorData raw word, OffErrorValue value word) tracks:
// - ErrorStateUncaptured (0): no frames recorded (e.g. an empty VM stack), OffErrorValue is undefined.
// - ErrorStateCaptured (1): OffErrorValue holds a private packed Array of 2 * count i32s (fn_index, pc).
// - ErrorStateFormatted (2): OffErrorValue holds the lazily formatted stack String cached on first read.
// - ErrorStateInline (low 2 bits == 3): zero-allocation inline capture for 1 or 2 frames:
//   - Frame 0 packed in OffErrorData: bits 0..1 = 3, bit 2 = is_no_pc, bits 3..33 = pc (31b), bits 34..63 = fn_index (30b).
//   - Frame 1 (optional) in OffErrorValue: `undefined` for 1 frame, or `BoxInt32` (bit 0 = is_no_pc, bits 1..15 = fn_index,
//     bits 16..31 = pc) for 2 frames. Formatting decodes lazily on first `.stack` read and caches into ErrorStateFormatted.
//

/// Maximum number of user frames retained by one Error.
export const MaxStackFrames: int = 64
const WithConstructor: int = MaxStackFrames + 1

/// The byte offsets of [[ErrorData]]'s words after the header (cell.mk's Error row: raw, then value).
export const OffErrorData: u64 = 16
/// The byte offset of [[ErrorData]]'s traced value word after the header (captured frames Array or formatted String).
export const OffErrorValue: u64 = 24

/// Low 2-bit tag mask in OffErrorData distinguishing ErrorData representations.
export const ErrorStateTagMask: u64 = 3
/// [[ErrorData]] state tags stored in OffErrorData: uncaptured (0), captured frames Array (1), formatted String (2).
export const ErrorStateUncaptured: u64 = 0
/// [[ErrorData]] state tag: OffErrorValue holds the private packed Array of captured (fn_index, pc) pairs.
export const ErrorStateCaptured: u64 = 1
/// [[ErrorData]] state tag: OffErrorValue holds the lazily formatted stack String.
export const ErrorStateFormatted: u64 = 2
/// [[ErrorData]] state tag (low 2 bits == 3): 1 or 2 frames packed inline without heap allocation.
export const ErrorStateInline: u64 = 3

const InlineF0FnMax: u32 = 0x3FFF_FFFF
const InlineF0PcMax: u32 = 0x7FFF_FFFF
const InlineF1FnMax: u32 = 0x7FFF
const InlineF1PcMax: u32 = 0xFFFF

/// True iff `state` (loaded from OffErrorData) encodes 1 or 2 inline-packed stack frames.
export IsInlineErrorState(state: u64): bool {
    return (state & ErrorStateTagMask) == ErrorStateInline
}

/// Inline-packed representation of 0..2 stack frames using only raw integer fields (no heap reference, CS38-safe).
export struct InlinePackedFrames {
    export data: u64
    export has_f1: bool
    export f1_bits: u32
}

/// Converts an `InlinePackedFrames` second-frame field into its `word.Value` (`Undefined` or `BoxInt32`).
export InlinePackedFrames.Val(&self): word.Value {
    return if self.has_f1 { word.BoxInt32(bits.U32AsI32(self.f1_bits)) } else { word.Undefined }
}

/// Packs 0, 1, or 2 frames into raw inline fields without heap allocation; returns none if > 2 frames or a
/// frame index / pc exceeds the inline bit budget.
export TryPackInlineFrames(count: int, f0: FramePc, f1: FramePc): ?InlinePackedFrames {
    if count == 0 {
        return some(InlinePackedFrames(data: ErrorStateUncaptured, has_f1: false, f1_bits: 0))
    }
    if count > 2 {
        return none
    }
    if f0.fn_index > InlineF0FnMax || (f0.pc != NoPc && f0.pc > InlineF0PcMax) {
        return none
    }
    f0_no_pc: u64 = if f0.pc == NoPc { 1 } else { 0 }
    f0_pc: u64 = if f0.pc == NoPc { 0 } else { u64(f0.pc) }
    data := ErrorStateInline | (f0_no_pc << 2) | (f0_pc << 3) | (u64(f0.fn_index) << 34)
    if count == 1 {
        return some(InlinePackedFrames(data: data, has_f1: false, f1_bits: 0))
    }
    if f1.fn_index > InlineF1FnMax || (f1.pc != NoPc && f1.pc > InlineF1PcMax) {
        return none
    }
    f1_no_pc: u32 = if f1.pc == NoPc { 1 } else { 0 }
    f1_pc: u32 = if f1.pc == NoPc { 0 } else { f1.pc }
    p1: u32 = f1_no_pc | (f1.fn_index << 1) | (f1_pc << 16)
    return some(InlinePackedFrames(data: data, has_f1: true, f1_bits: p1))
}

/// Decodes 1 or 2 inline-packed frames from `(state, val)` into `out` and returns their count.
export DecodeInlineFrames(state: u64, val: word.Value, out: mut [MaxStackFrames]FramePc): int {
    if !IsInlineErrorState(state) {
        return 0
    }
    f0_no_pc := ((state >> 2) & 1) != 0
    f0_pc := if f0_no_pc { NoPc } else { Trunc[u32]((state >> 3) & u64(InlineF0PcMax)) }
    f0_fn := Trunc[u32]((state >> 34) & u64(InlineF0FnMax))
    out[0] = FramePc(fn_index: f0_fn, pc: f0_pc)
    if word.IsInt32(val) {
        p1 := bits.I32Bits(word.UnboxInt32(val))
        f1_no_pc := (p1 & 1) != 0
        f1_fn := (p1 >> 1) & InlineF1FnMax
        f1_pc := if f1_no_pc { NoPc } else { (p1 >> 16) & InlineF1PcMax }
        out[1] = FramePc(fn_index: f1_fn, pc: f1_pc)
        return 2
    }
    return 1
}

/// Capture the active VM frames into an initialized Error, eliding the
/// constructor when supplied. Stack capture never calls a user property.
export CaptureErrorFrames(env: mut Env, idx: u32, self_fp: ?u64): vm.Error!void {
    var frames: [WithConstructor]FramePc = [FramePc(fn_index: 0, pc: 0); WithConstructor]
    count := WalkStack(&*env, mut frames)
    if count == 0 {
        return
    }
    var start := 0
    if fp := self_fp {
        if fp < env.vs.CommittedBytes() && frames[0].fn_index == stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord)) {
            start = 1
        }
    }
    if count == start {
        return
    }
    n := if count - start > MaxStackFrames { MaxStackFrames } else { count - start }
    if packed := TryPackInlineFrames(n, frames[start], frames[start + 1]) {
        var h := HeapOf(mut *env.s)
        rec := env.ss.GetShape(h.ShapeId(idx))
        size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
        if !h.StoreValue(idx, size, OffErrorValue, packed.Val()) || !h.StoreRaw64(idx, size, OffErrorData, packed.data) {
            fail vm.RangeError
        }
        return
    }
    try StoreLongTrace(env, idx, frames[start..(start + n)])
}

StoreLongTrace(env: mut Env, idx: u32, frames: []FramePc): vm.Error!void {
    sid := try env.ss.GetOrCreateRootShape(none, ArrayRootKey(&*env))
    shape := env.ss.GetShape(sid)
    var h := HeapOf(mut *env.s)
    arr := try exotic.ArrayCreate(mut h, sid, &shape, 0)
    len := Trunc[u32](frames.Len() * 2)
    store := try elements.NewLatticeStore(mut h, elements.KindPackedInt32, len, len, 0)
    for i in 0..frames.Len() {
        at := Trunc[u32](2 * i)
        if !elements.WriteSlot(mut h, &store, at, word.BoxInt32(bits.U32AsI32(frames[i].fn_index)), true) ||
            !elements.WriteSlot(mut h, &store, at +% 1, word.BoxInt32(bits.U32AsI32(frames[i].pc)), true) {
            fail vm.RangeError
        }
    }
    if !elements.InstallStore(mut h, arr, &store) || !elements.SetArrayLengthField(mut h, arr, len) {
        fail vm.RangeError
    }
    rec := env.ss.GetShape(h.ShapeId(idx))
    size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    if !h.StoreValue(idx, size, OffErrorValue, word.EncodeObjectUnchecked(arr)) || !h.StoreRaw64(idx, size, OffErrorData, ErrorStateCaptured) {
        fail vm.RangeError
    }
}

/// Read the Error's own internal data before any user code can run.
/// Return the cached string, or copy only numeric PCs and function ids.
export ReadErrorFrames(
    env: mut Env, idx: u32, out: mut [MaxStackFrames]FramePc,
): (cached: word.Value, count: int) {
    var h := HeapOf(mut *env.s)
    rec := env.ss.GetShape(h.ShapeId(idx))
    if rec.instance_type != cell.InstanceError {
        return (cached: word.Undefined, count: 0)
    }
    size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    state := h.LoadValue(idx, size, OffErrorData)
    val := h.LoadValue(idx, size, OffErrorValue)
    if state == ErrorStateFormatted && word.IsString(val) {
        return (cached: val, count: 0)
    }
    if IsInlineErrorState(state) {
        return (cached: word.Undefined, count: DecodeInlineFrames(state, val, out))
    }
    if state != ErrorStateCaptured || !word.IsObject(val) {
        return (cached: word.Undefined, count: 0)
    }
    arr := word.RefIndex(val)
    store := elements.ReadStore(&h, arr)
    n := int(store.len / 2)
    if store.kind != elements.KindPackedInt32 || n > MaxStackFrames {
        return (cached: word.Undefined, count: 0)
    }
    for i in 0..n {
        at := Trunc[u32](2 * i)
        fn_w := elements.ReadSlot(&h, &store, at) else { word.BoxInt32(0) }
        pc_w := elements.ReadSlot(&h, &store, at +% 1) else { word.BoxInt32(-1) }
        out[i] = FramePc(
            fn_index: bits.I32Bits(word.UnboxInt32(fn_w)),
            pc: bits.I32Bits(word.UnboxInt32(pc_w)),
        )
    }
    return (cached: word.Undefined, count: n)
}
