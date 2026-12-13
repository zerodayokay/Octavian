// Why: Ordinary numeric arrays can populate a typed view without allocating a result per iterator step.
// What: Guards for the built-in Array iterator and a checked Number copy for local buffers.
// How: Only elide iteration when there is no call into script between reading the list and consuming it.
// Any observable iterator, conversion, mapper or custom constructor keeps the complete iterator record.

import builtins.array
import oct_base.bits
import oct_heap.word
import oct_object.elements
import oct_object.realm
import oct_object.value
import runtime
import std.simd

// %TypedArray%.from with either a mapper or a custom constructor must finish
// reading its input before that user code can mutate the source.
NumberConstructor(env: &runtime.Env, ctor: word.Value): bool {
    for id in [
        realm.IntrinsicId.Int8Array, realm.IntrinsicId.Uint8Array, realm.IntrinsicId.Uint8ClampedArray,
        realm.IntrinsicId.Int16Array, realm.IntrinsicId.Uint16Array, realm.IntrinsicId.Int32Array,
        realm.IntrinsicId.Uint32Array, realm.IntrinsicId.Float16Array, realm.IntrinsicId.Float32Array,
        realm.IntrinsicId.Float64Array,
    ] {
        if ctor == env.realm.GetIntrinsic(id) {
            return true
        }
    }
    return false
}

// ECMA-262 23.2.3.26.1 SetTypedArrayFromArrayLike (sec-settypedarrayfromarraylike)
// Reopen both stores after allocation or any other possible collection. No
// heap reference leaves this operation. Shared and external stores keep
// their ordered writes and hooks in TypedArraySetElement.
CopyDenseNumbers(
    env: mut runtime.Env, t: &runtime.Temps, dst_slot: u64, src_slot: u64, offset: u64, len: u64,
): ?word.Value {
    sv := array.DenseInput(env, t, src_slot, true) else { return none }
    if u64(sv.len) != len {
        return none
    }
    dst := t.Load(&*env.vs, dst_slot)
    kind := TypedArrayKindOf(&*env, dst) else { return none }
    spec := SpecOf(kind)
    if spec.is_bigint {
        return none
    }
    w := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(dst), kind)
    capacity := TypedArrayLength(&w)
    if IsTypedArrayOutOfBounds(&w) || offset > capacity || len > capacity -% offset {
        return none
    }
    sr := OpenStoreRef(&*env, w.buf_idx) else { return none }
    if sr.backing_kind != StoreKindHeap {
        return none
    }
    if sv.kind == elements.KindPackedInt32 || sv.kind == elements.KindPackedDouble {
        pos := w.byte_offset +% (offset << spec.elem_shift)
        return PackWindow(&*env, &sv, &sr, &spec, pos)
    }
    reader := env.s.bt.ReadCell(env.s.c, sv.idx, sv.size) else { return none }
    for i in 0..len {
        if (i & PollMask) == 0 && runtime.TermPending(&*env) {
            return some(word.Term)
        }
        v := elements.ReadStoreSlot(&reader, &sv, sv.start +% Trunc[u32](i)) else { return none }
        if !word.IsNumber(v) {
            return none
        }
        pos := w.byte_offset +% ((offset +% i) << spec.elem_shift)
        if !WriteTypedElementToStore(&*env, &sr, pos, kind, value.NumberValue(v), 0) {
            return none
        }
    }
    return some(word.Undefined)
}

// One interrupt interval of bytes. Wider views poll more frequently.
const PackBytes: int = Cast[int](PollMask + 1)
const IntSlotShift: u64 = 2
const DoubleSlotShift: u64 = 3

// The window is a checked part of a different cell from the destination.
// Packed doubles contain binary64, with NaNs already canonicalized. Int32
// slots in both signed and unsigned 32-bit views have the same low bits.
PackWindow(
    env: &runtime.Env, sv: &elements.StoreView, sr: &StoreRef, spec: &TypedArraySpec, dst: u64,
): ?word.Value {
    if sv.idx == sr.store_idx || sr.store_size < elements.StoreHeaderBytes {
        return none
    }
    len := u64(sv.len)
    cap := sr.store_size -% elements.StoreHeaderBytes
    if dst > cap || len > ((cap -% dst) >> spec.elem_shift) {
        return none
    }
    ints := sv.kind == elements.KindPackedInt32
    shift := if ints { IntSlotShift } else { DoubleSlotShift }
    src := elements.StoreHeaderBytes +% (u64(sv.start) << shift)
    pos := elements.StoreHeaderBytes +% dst
    if (ints && (spec.kind == TypedArrayKind.Int32 || spec.kind == TypedArrayKind.Uint32)) ||
        (!ints && spec.kind == TypedArrayKind.Float64) {
        bytes := env.s.bt.CellBytes(env.s.c, sv.idx, sv.size, src, len << shift) else { return none }
        var first: u64 = 0
        for first < len {
            if runtime.TermPending(env) {
                return some(word.Term)
            }
            limit := if len -% first > PollMask { first +% PollMask +% 1 } else { len }
            offset := first << shift
            if !env.s.bt.WriteBufferBytes(env.s.c, sr.store_idx, sr.store_size, pos +% offset,
                bytes[Cast[int](offset)..Cast[int](limit << shift)]) {
                return none
            }
            first = limit
        }
        return some(word.Undefined)
    }
    bytes := env.s.bt.CellBytes(env.s.c, sv.idx, sv.size, src, len << shift) else { return none }
    var chunk: [PackBytes]u8 = [0; PackBytes]
    batch := Cast[u64](PackBytes) >> spec.elem_shift
    var start: u64 = 0
    for start < len {
        if runtime.TermPending(env) {
            return some(word.Term)
        }
        count := if len -% start > batch { batch } else { len -% start }
        off := Cast[int](start << shift)
        used := Cast[int](count << spec.elem_shift)
        if !PackChunk(bytes[off..off + Cast[int](count << shift)], shift, spec, Cast[int](count), mut chunk[0..used]) ||
            !env.s.bt.WriteBufferBytes(env.s.c, sr.store_idx, sr.store_size,
                pos +% (start << spec.elem_shift), chunk[0..used]) {
            return none
        }
        start = start +% count
    }
    return some(word.Undefined)
}

// Integer destinations share ToUint32 and take its low bytes. Specialize
// their widths before looping. Clamped and floating-point writes use the
// same scalar encoders as DataView and element stores.
PackChunk(
    src: []u8, shift: u64, spec: &TypedArraySpec, count: int, out: mut []u8,
): bool {
    return match spec.kind {
        TypedArrayKind.Int8 | TypedArrayKind.Uint8 { PackWidth[0](src, shift, count, out) }
        TypedArrayKind.Int16 | TypedArrayKind.Uint16 { PackWidth[1](src, shift, count, out) }
        TypedArrayKind.Int32 | TypedArrayKind.Uint32 { PackWidth[2](src, shift, count, out) }
        _ { PackFloat(src, shift, spec, count, out) }
    }
}

// Eight lanes consume a cache line of packed doubles and produce a
// complete 16-byte block for 16-bit samples on little-endian targets.
const PackLanes: int = 8
// Consecutive integers in [2^52, 2^53) differ by one mantissa bit.
// Bias by the midpoint of that interval. The bias has zero low bits.
const PackLimit: f64 = 2251799813685248.0 // 2^51
const PackBias: f64 = PackLimit * 3.0

PackWidth[const LogSize: int](src: []u8, shift: u64, count: int, out: mut []u8): bool {
    var first := 0
    for count - first >= PackLanes {
        at := first << shift
        lanes := if shift == IntSlotShift {
            simd.Vec[u8, 32].FromSlice(src, at).Reinterpret[i32, 8]()
        } else {
            block := simd.Vec[u8, 64].FromSlice(src, at).Reinterpret[f64, 8]()
            // Add only after truncating. The sum is exact, so the low
            // mantissa bits are ToUint32 even for negative integers.
            // Leave wider and nonfinite lanes to the scalar encoder.
            if !(block.Abs() < simd.Vec[f64, 8].Splat(PackLimit)).All() { break }
            biased := block.RoundToZero() + simd.Vec[f64, 8].Splat(PackBias)
            biased.Reinterpret[u64, 8]().Trunc[i32]()
        }
        pos := first << LogSize
        if LogSize == 0 {
            lanes.Trunc[u8]().CopyTo(out, pos)
        } else if LogSize == 1 {
            lanes.Trunc[u16]().Reinterpret[u8, 16]().CopyTo(out, pos)
        } else {
            lanes.Reinterpret[u8, 32]().CopyTo(out, pos)
        }
        first += PackLanes
    }
    for i in first..count {
        at := i << shift
        encoded := if shift == IntSlotShift {
            (bits.ReadU32LE(src, at) else { return false })
        } else {
            raw := bits.ReadU64LE(src, at) else { return false }
            bits.ToUint32(f64.FromBits(raw))
        }
        pos := i << LogSize
        if LogSize == 0 {
            out[pos] = Trunc[u8](encoded)
        } else if LogSize == 1 {
            out[pos] = Trunc[u8](encoded)
            out[pos + 1] = Trunc[u8](encoded >> BitsPerByte)
        } else if !bits.WriteU32LE(out, pos, encoded) {
            return false
        }
    }
    return true
}

PackFloat(
    src: []u8, shift: u64, spec: &TypedArraySpec, count: int, out: mut []u8,
): bool {
    for i in 0..count {
        at := i << shift
        n := if shift == IntSlotShift {
            raw := bits.ReadU32LE(src, at) else { return false }
            f64(bits.U32AsI32(raw))
        } else {
            raw := bits.ReadU64LE(src, at) else { return false }
            f64.FromBits(raw)
        }
        encoded := runtime.TaEncodeBits(spec.instance_type, n, 0)
        pos := i << spec.elem_shift
        if spec.elem_shift == 0 {
            out[pos] = Trunc[u8](encoded)
        } else if spec.elem_shift == 1 {
            out[pos] = Trunc[u8](encoded)
            out[pos + 1] = Trunc[u8](encoded >> BitsPerByte)
        } else if spec.elem_shift == 2 {
            if !bits.WriteU32LE(out, pos, Trunc[u32](encoded)) {
                return false
            }
        } else if !bits.WriteU64LE(out, pos, encoded) {
            return false
        }
    }
    return true
}
