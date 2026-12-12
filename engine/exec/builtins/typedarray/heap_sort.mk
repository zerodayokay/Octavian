// Why: The default typed-array order can be computed without boxing or executing script.
// What: SortHeapView, a byte histogram and stable radix passes for wider elements.
// How: Read one verified unshared span. Move exact representations in scratch,
// grouping NaNs last and ordering negative zero before positive zero.

import builtins.buffer
import oct_heap.word
import runtime

const RadixBins: int = 256
const RadixMask: u64 = Cast[u64](RadixBins - 1)
const SignedByteBias: int = RadixBins / 2
const Float16Infinity: u64 = 0x7c00
const Float32Infinity: u64 = 0x7f80_0000
const Float64Infinity: u64 = 0x7ff0_0000_0000_0000

// ECMA-262 23.2.4.8 CompareTypedArrayElements, steps 5-11. For unsigned
// integers the storage order is already the sort key. Signed integers flip
// the top bit. IEEE negative magnitudes run in reverse, including -0.
struct RadixOrder {
    shift: u64
    width: u64
    sign: u64
    infinity: u64
}

OrderFor(spec: &TypedArraySpec): RadixOrder {
    sign := match spec.kind {
        TypedArrayKind.Uint16 | TypedArrayKind.Uint32 | TypedArrayKind.BigUint64 { u64(0) }
        _ { u64(1) << (spec.elem_size *% BitsPerByte -% 1) }
    }
    inf := match spec.kind {
        TypedArrayKind.Float16 { Float16Infinity }
        TypedArrayKind.Float32 { Float32Infinity }
        TypedArrayKind.Float64 { Float64Infinity }
        _ { u64(0) }
    }
    return RadixOrder(shift: spec.elem_shift, width: spec.elem_size, sign: sign, infinity: inf)
}

RadixOrder.Key(&self, raw: u64): u64 {
    if self.infinity != 0 {
        if (raw & (self.sign -% 1)) > self.infinity {
            // All NaNs have the same key. Stable scatter preserves payload order.
            return ~u64(0)
        }
        if (raw & self.sign) != 0 {
            return ~raw
        }
    }
    return raw ^ self.sign
}

// Count before scattering in input order. No element is split across chunks.
// Every bucket count and prefix fits in u32 because len <= MaxSortItems.
RadixPass(env: &runtime.Env, order: &RadixOrder, src: []u8, dst: mut []u8, len: u64, digit: u64): bool {
    var counts: [RadixBins]u32 = [0; RadixBins]
    shift := digit *% BitsPerByte
    for i in 0..len {
        if (i & PollMask) == PollMask && runtime.TermPending(env) {
            return false
        }
        key := order.Key(ElementBits(src, i, order.shift))
        bin := Cast[int]((key >> shift) & RadixMask)
        counts[bin] += 1
    }
    var next: u32 = 0
    for i in 0..RadixBins {
        n := counts[i]
        counts[i] = next
        next += n
    }
    width := Cast[int](order.width)
    for i in 0..len {
        if (i & PollMask) == PollMask && runtime.TermPending(env) {
            return false
        }
        key := order.Key(ElementBits(src, i, order.shift))
        bin := Cast[int]((key >> shift) & RadixMask)
        from := Cast[int](i << order.shift)
        to := Cast[int](u64(counts[bin]) << order.shift)
        (mut dst[to..to + width]).CopyFrom(src[from..from + width])
        counts[bin] += 1
    }
    return true
}

// Separate the borrow of the input from publication to a possibly identical
// destination. All wider elements have even widths, so the last pass ends in b.
ScatterView(env: &runtime.Env, src: &TypedArrayWitness, spec: &TypedArraySpec, a: mut []u8, b: mut []u8): ?bool {
    bytes := HeapViewBytes(env, src) else {
        return none
    }
    len := TypedArrayLength(src)
    order := OrderFor(spec)
    if !RadixPass(env, &order, bytes, a, len, 0) {
        return some(false)
    }
    for digit in 1..spec.elem_size {
        if digit % 2 != 0 {
            if !RadixPass(env, &order, a[..], b, len, digit) {
                return some(false)
            }
        } else if !RadixPass(env, &order, b[..], a, len, digit) {
            return some(false)
        }
    }
    return some(true)
}

CountView(env: &runtime.Env, src: &TypedArrayWitness, counts: mut []u32): ?bool {
    bytes := HeapViewBytes(env, src) else {
        return none
    }
    for i in 0..bytes.Len() {
        if (Cast[u64](i) & PollMask) == PollMask && runtime.TermPending(env) {
            return some(false)
        }
        counts[int(bytes[i])] += 1
    }
    return some(true)
}

// A byte view needs only fixed-size stack storage, even for a very large sort.
SortBytes(env: &runtime.Env, src: &TypedArrayWitness, dst: &TypedArrayWitness): ?word.Value {
    var counts: [RadixBins]u32 = [0; RadixBins]
    counted := CountView(env, src, mut counts) else {
        return none
    }
    if !counted {
        return some(word.Term)
    }
    bias := if src.kind == TypedArrayKind.Int8 { SignedByteBias } else { 0 }
    var chunk: [SortedChunkBytes]u8 = [0; SortedChunkBytes]
    var cursor := dst.byte_offset
    var used := 0
    for k in 0..RadixBins {
        bin := (k + bias) % RadixBins
        for _ in 0..counts[bin] {
            chunk[used] = Trunc[u8](bin)
            used += 1
            if used == SortedChunkBytes {
                if runtime.TermPending(env) {
                    return some(word.Term)
                }
                if !buffer.WriteArrayBufferSlice(env, dst.buf_idx, cursor, chunk[..]) {
                    return some(word.Exc)
                }
                cursor = cursor +% Cast[u64](used)
                used = 0
            }
        }
    }
    if used > 0 && !buffer.WriteArrayBufferSlice(env, dst.buf_idx, cursor, chunk[0..used]) {
        return some(word.Exc)
    }
    return some(word.True)
}

const SortedChunkBytes: int = Cast[int](PollMask + 1)

// A failed scratch allocation is still eligible for the rooted merge sort. No
// store occurs until all scratch has been allocated and sorting has completed.
SortHeapView(env: &runtime.Env, src: &TypedArrayWitness, dst: &TypedArrayWitness): ?word.Value {
    if IsTypedArrayOutOfBounds(src) || IsTypedArrayOutOfBounds(dst) || src.kind != dst.kind {
        return none
    }
    len := TypedArrayLength(src)
    if len == 0 || len > MaxSortItems || len != TypedArrayLength(dst) {
        return none
    }
    target := OpenStoreRef(env, dst.buf_idx) else {
        return none
    }
    source := OpenStoreRef(env, src.buf_idx) else {
        return none
    }
    if target.backing_kind != StoreKindHeap || source.backing_kind != StoreKindHeap {
        return none
    }
    spec := SpecOf(src.kind)
    if spec.elem_size == 1 {
        return SortBytes(env, src, dst)
    }
    size := Cast[int](len << spec.elem_shift)
    var sc := env.scratch.Sub() else {
        return none
    }
    defer sc.Free()
    var a := sc.Slice[u8](size) else {
        return none
    }
    var b := sc.Slice[u8](size) else {
        return none
    }
    sorted := ScatterView(env, src, &spec, mut a[..], mut b[..]) else {
        return none
    }
    if !sorted {
        return some(word.Term)
    }
    var off := 0
    for off < size {
        if runtime.TermPending(env) {
            return some(word.Term)
        }
        end := if size - off < SortedChunkBytes { size } else { off + SortedChunkBytes }
        if !buffer.WriteArrayBufferSlice(env, dst.buf_idx, dst.byte_offset +% Cast[u64](off), b[off..end]) {
            return some(word.Exc)
        }
        off = end
    }
    return some(word.True)
}
