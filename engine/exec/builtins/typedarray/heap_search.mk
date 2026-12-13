// Why: Reading an agent-local typed view need not open the buffer or allocate a BigInt for every element.
// What: HeapViewBytes, SearchHeap and the byte, number and BigInt search kernels.
// How: Re-witness after fromIndex coercion, borrow only the verified payload and poll between bounded scans.

import oct_base.bits
import oct_heap.word
import oct_object.bigint
import oct_object.elements
import oct_object.value
import runtime
import std.simd

// All spans returned here expire at the next allocation, call to script or store mutation.
// The store kind excludes shared bytes, Wasm memory and external callbacks.
HeapViewBytes(env: &runtime.Env, w: &TypedArrayWitness): ?[]u8 from env {
    if IsTypedArrayOutOfBounds(w) {
        return none
    }
    sr := OpenStoreRef(env, w.buf_idx) else {
        return none
    }
    if sr.backing_kind != StoreKindHeap || sr.store_size < elements.StoreHeaderBytes {
        return none
    }
    bytes := TypedArrayByteLength(w)
    cap := sr.store_size -% elements.StoreHeaderBytes
    if w.byte_offset > cap || bytes > cap -% w.byte_offset || TypedArrayLength(w) != bytes >> SpecOf(w.kind).elem_shift {
        return none
    }
    return env.s.bt.CellBytes(env.s.c, sr.store_idx, sr.store_size, elements.StoreHeaderBytes +% w.byte_offset, bytes)
}

enum SearchMode {
    Includes
    IndexOf
    LastIndexOf
}

SearchMiss(mode: SearchMode): word.Value {
    return if mode == SearchMode.Includes { word.False } else { word.BoxInt32(-1) }
}

SearchHit(mode: SearchMode, index: u64): word.Value {
    return if mode == SearchMode.Includes { word.True } else { LenWord(index) }
}

// ECMA-262 23.2.3.16, 23.2.3.17 and 23.2.3.20, after ToIntegerOrInfinity.
// Only includes does Get on missing indices. The index methods skip them.
// A non-heap store keeps its own ordered access path, including tear-free shared reads.
SearchHeap(env: &runtime.Env, fp: u64, start: u64, end: u64, mode: SearchMode): ?word.Value {
    receiver := runtime.ThisArg(env, fp)
    kind := TypedArrayKindOf(env, receiver) else {
        return none
    }
    w := MakeTypedArrayWithBufferWitnessRecord(env, word.RefIndex(receiver), kind)
    key := runtime.Arg(env, fp, 0)
    len := if IsTypedArrayOutOfBounds(&w) { u64(0) } else { TypedArrayLength(&w) }
    if mode == SearchMode.Includes && word.IsUndefined(key) && start < end && len < end {
        return some(word.True)
    }
    limit := MinU64(len, end)
    if start >= limit {
        return some(SearchMiss(mode))
    }
    bytes := HeapViewBytes(env, &w) else {
        return none
    }
    spec := SpecOf(kind)
    if spec.is_bigint {
        needle := BigIntNeedle(env, key, kind) else {
            return some(SearchMiss(mode))
        }
        return some(FindBigInt(env, bytes, needle, start, limit, mode))
    }
    if !word.IsNumber(key) {
        return some(SearchMiss(mode))
    }
    n := value.NumberValue(key)
    if spec.elem_size == 1 {
        return some(FindByte(env, bytes, n, kind, start, limit, mode))
    }
    return some(FindNumber(env, bytes, n, &spec, start, limit, mode))
}

const SignedByteMin: f64 = -128.0
const SignedByteMax: f64 = 127.0
const UnsignedByteMax: f64 = 255.0

FindByte(env: &runtime.Env, bytes: []u8, n: f64, kind: TypedArrayKind, start: u64, limit: u64, mode: SearchMode): word.Value {
    signed := kind == TypedArrayKind.Int8
    lo := if signed { SignedByteMin } else { 0.0 }
    hi := if signed { SignedByteMax } else { UnsignedByteMax }
    if !(n >= lo && n <= hi) || f64(Cast[i32](n)) != n {
        return SearchMiss(mode)
    }
    needle := Trunc[u8](Cast[i32](n))
    backwards := mode == SearchMode.LastIndexOf
    var remaining := limit -% start
    for remaining > 0 {
        count := MinU64(remaining, PollMask +% 1)
        off := if backwards { start +% remaining -% count } else { limit -% remaining }
        part := bytes[Cast[int](off)..Cast[int](off +% count)]
        hit := if backwards { simd.LastIndexByte(part, needle) } else { simd.IndexByte(part, needle) }
        if at := hit {
            return SearchHit(mode, off +% Cast[u64](at))
        }
        remaining = remaining -% count
        if remaining != 0 && runtime.TermPending(env) {
            return word.Term
        }
    }
    return SearchMiss(mode)
}

const BitsPerByte: u64 = 8

// Typed array element bits in the engine's little-endian storage order. Callers
// established that the span contains the whole view and the index is below its length.
ElementBits(bytes: []u8, index: u64, shift: u64): u64 {
    at := Cast[int](index << shift)
    if shift == 1 {
        return u64(bytes[at]) | (u64(bytes[at + 1]) << BitsPerByte)
    }
    if shift == 2 {
        return u64(bits.ReadU32LE(bytes, at) else { 0 })
    }
    return bits.ReadU64LE(bytes, at) else { 0 }
}

FindNumber(env: &runtime.Env, bytes: []u8, n: f64, spec: &TypedArraySpec, start: u64, limit: u64, mode: SearchMode): word.Value {
    nan := n != n
    if nan && mode != SearchMode.Includes {
        return SearchMiss(mode)
    }
    for i in 0..(limit -% start) {
        if (i & PollMask) == PollMask && runtime.TermPending(env) {
            return word.Term
        }
        k := if mode == SearchMode.LastIndexOf { limit -% 1 -% i } else { start +% i }
        raw := ElementBits(bytes, k, spec.elem_shift)
        x := match spec.kind {
            TypedArrayKind.Int16 { f64(Trunc[i16](raw)) }
            TypedArrayKind.Uint16 | TypedArrayKind.Uint32 { Cast[f64](raw) }
            TypedArrayKind.Int32 { f64(Trunc[i32](raw)) }
            TypedArrayKind.Float16 { bits.Float16ToF64(Trunc[u16](raw)) }
            TypedArrayKind.Float32 { f64(f32.FromBits(Trunc[u32](raw))) }
            TypedArrayKind.Float64 { f64.FromBits(raw) }
            _ { return SearchMiss(mode) }
        }
        if x == n || (nan && x != x) {
            return SearchHit(mode, k)
        }
    }
    return SearchMiss(mode)
}

const SignedBigIntSign: u64 = 0x8000_0000_0000_0000

// Search compares mathematical integers. A wider key must never wrap modulo 2^64.
BigIntNeedle(env: &runtime.Env, key: word.Value, kind: TypedArrayKind): ?u64 {
    if !word.IsBigInt(key) {
        return none
    }
    cl := bigint.Cells(c: env.s.c, bt: &*env.s.bt)
    idx := word.RefIndex(key)
    limbs := cl.LimbCount(idx)
    if limbs == 0 {
        return some(u64(0))
    }
    if limbs > 1 {
        return none
    }
    mag := cl.Limb(idx, limbs, 0)
    if cl.IsNegative(idx) {
        if kind == TypedArrayKind.BigUint64 || mag > SignedBigIntSign {
            return none
        }
        return some(u64(0) -% mag)
    }
    if kind == TypedArrayKind.BigInt64 && mag >= SignedBigIntSign {
        return none
    }
    return some(mag)
}

const BigIntElementShift: u64 = 3

// One cache line of 64-bit integers. Skip blocks without a match in either
// direction. Search the first matching block in scalar order so repeated
// values return the correct index even at an unaligned start or end.
const BigIntLanes: u64 = 8
FindBigInt(env: &runtime.Env, bytes: []u8, needle: u64, start: u64, limit: u64, mode: SearchMode): word.Value {
    backwards := mode == SearchMode.LastIndexOf
    target := simd.Vec[u64, 8].Splat(needle)
    var remaining := limit -% start
    for remaining >= BigIntLanes {
        off := if backwards { start +% remaining -% BigIntLanes } else { limit -% remaining }
        keys := simd.Vec[u8, 64].FromSlice(bytes, Cast[int](off << BigIntElementShift)).Reinterpret[u64, 8]()
        if (keys == target).Any() { break }
        remaining = remaining -% BigIntLanes
        if ((limit -% start -% remaining) & PollMask) == 0 && runtime.TermPending(env) {
            return word.Term
        }
    }
    count := MinU64(remaining, BigIntLanes)
    for i in 0..count {
        k := if backwards { start +% remaining -% 1 -% i } else { limit -% remaining +% i }
        if ElementBits(bytes, k, BigIntElementShift) == needle {
            return SearchHit(mode, k)
        }
    }
    return SearchMiss(mode)
}
