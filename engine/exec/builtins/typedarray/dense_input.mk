// Why: Ordinary numeric arrays can populate a typed view without allocating a result per iterator step.
// What: Guards for the built-in Array iterator and a checked Number copy for local buffers.
// How: Only elide iteration when there is no call into script between reading the list and consuming it.
// Any observable iterator, conversion, mapper or custom constructor keeps the complete iterator record.

import builtins.array
import oct_heap.word
import oct_object.elements
import oct_object.realm
import oct_object.value
import runtime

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
