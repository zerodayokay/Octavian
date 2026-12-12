// Why: unsafe address, slice, and atomic operations inside oct_heap.trusted must be confined to one audited helper module inaccessible outside the perimeter.
// What: module-private RawWrite, RawRead, RawContextRef, RawRef, RawRefMut, RawAtomic*, RawPtrU8, RawCustomAlloc, RawSliceBytes, RawCopyBytes, RawMoveBytes, RawAtomicCopy, RawReadPlainWords, RawWritePlainWords, RawPlainBytesEqual, and RawZero* helpers.
// How: every helper carries an explicit unsafe invariant block requiring callers in trusted to establish bounds, alignment, commit state, and ownership beforehand.

import std.atomic
import std.mem
import std.raw

// Centralized, tightly audited low-level memory primitives for `oct_heap.trusted`.
// Every caller in `oct_heap.trusted` establishes bounds, alignment, commit, and concurrency preconditions
// before calling into this file; all functions are module-private so safe layers outside the perimeter
// cannot invoke raw address operations directly.

AlignAddr16(buf_ptr: *u64): uint {
    addr := raw.Addr(buf_ptr)
    return (addr +% 15) & (0xFFFF_FFFF_FFFF_FFFF ^ 15)
}

// Writes `val` of type `T` into committed, `AlignOf[T]`-aligned writable memory at `addr`.
RawWrite[T](addr: u64, val: T) {
    unsafe "invariant: [addr, addr + SizeOf[T]()) lies in committed writable trusted/cage memory aligned to AlignOf[T]() owned exclusively by the caller (or unpublished before release); established by: caller bounds, alignment, and lock/exclusivity checks" {
        raw.Write[T](raw.FromAddr[T](Trunc[uint](addr)), val)
    }
}

// Decodes a committed, `AlignOf[T]`-aligned address into a shared reference `&T`.
RawContextRef[T](ctx: uint): &T {
    unsafe "invariant: ctx is a nonzero AlignOf[T]()-aligned address of an initialized live T in committed memory that outlives the borrow (and is mutated only through atomic/interior-mutable fields); established by: caller reservation/table/bounds/hook lifetime checks" {
        return &*raw.FromAddr[T](ctx)
    }
}

// Returns a shared reference `&T` at `addr` whose lifetime is anchored to `anchor`.
RawRef[A, T](anchor: &A, addr: u64): &T from anchor {
    _ = anchor
    unsafe "invariant: [addr, addr + SizeOf[T]()) is an initialized, AlignOf[T]()-aligned value of type T in committed memory that remains live and unmutated (except through atomic/interior-mutable fields) while anchor is borrowed; established by: caller reservation/table/lock invariant" {
        return &*raw.FromAddr[T](Trunc[uint](addr))
    }
}

// Reads a `Plain` value of type `T` from committed, `AlignOf[T]`-aligned `addr`.
RawRead[T: Plain](addr: u64): T {
    unsafe "invariant: [addr, addr + SizeOf[T]()) lies in committed readable trusted/cage memory aligned to AlignOf[T]() with no conflicting concurrent non-atomic writer; established by: caller bounds, alignment, and ownership checks" {
        return raw.Read[T](raw.FromAddr[T](Trunc[uint](addr)))
    }
}

// Returns an exclusive reference `mut T` at `addr` whose lifetime is anchored to `anchor`.
RawRefMut[A, T](anchor: mut A, addr: u64): mut T from anchor {
    _ = anchor
    unsafe "invariant: [addr, addr + SizeOf[T]()) is an initialized, AlignOf[T]()-aligned value of type T in committed writable memory with exclusive access guaranteed for the duration of anchor's mut borrow; established by: caller lock guard or exclusive owner split" {
        return mut *raw.FromAddr[T](Trunc[uint](addr))
    }
}

// Returns an atomic reference at aligned committed `addr`.
RawAtomicU64(addr: u64): &atomic.Atomic[u64] {
    return RawContextRef[atomic.Atomic[u64]](Trunc[uint](addr))
}

RawAtomicU32(addr: u64): &atomic.Atomic[u32] {
    return RawContextRef[atomic.Atomic[u32]](Trunc[uint](addr))
}

RawAtomicU16(addr: u64): &atomic.Atomic[u16] {
    return RawContextRef[atomic.Atomic[u16]](Trunc[uint](addr))
}

RawAtomicU8(addr: u64): &atomic.Atomic[u8] {
    return RawContextRef[atomic.Atomic[u8]](Trunc[uint](addr))
}

// Converts a live trusted-allocator address to `*u8` for `mem.AllocTable.alloc`.
RawPtrU8(addr: u64): *u8 {
    return raw.Of(RawContextRef[u8](Trunc[uint](addr)))
}

// Wraps a trusted allocator pointer and vtable into a borrowed `Alloc` anchored to `anchor`.
RawCustomAlloc[A](anchor: &A, ctx: *u8, tbl: &mem.AllocTable): Alloc from anchor, tbl {
    _ = anchor
    unsafe "invariant: ctx outlives the returned Alloc and every allocation made through tbl (or is null for unreachable fallback); established by: `from anchor` lifetime and caller AsAlloc" {
        return mem.Custom(ctx, tbl)
    }
}

// Views `[addr, addr + len)` as a shared byte slice anchored to `anchor`.
RawSliceBytes[A](anchor: &A, addr: u64, len: int): []u8 from anchor {
    _ = anchor
    unsafe "invariant: [addr, addr + len) is initialized immutable committed memory that stays live while anchor is borrowed; established by: caller table/image lifetime and length prefix" {
        return raw.Slice[u8](raw.FromAddr[u8](Trunc[uint](addr)), len)
    }
}

// Copies `src.Len()` bytes from `src` into writable memory at `dst_addr` (overlap-safe).
RawCopyBytes(dst_addr: u64, src: []u8) {
    n := src.Len()
    if n <= 0 {
        return
    }
    RawMoveBytes(Trunc[uint](dst_addr), raw.Addr(raw.Data(src)), n)
}

// Both addresses have already been checked. A caller may move bytes within one unshared store.
RawMoveBytes(dst: uint, src: uint, n: int) {
    unsafe "invariant: n bytes at dst are exclusively writable and n bytes at src are readable, with overlap allowed by Move; established by: fresh storage and a source slice or both CellSpanAddr checks on agent-local raw data" {
        raw.Move[u8](raw.FromAddr[u8](dst), raw.FromAddr[u8](src), n)
    }
}

// Overlap-safe element-wise relaxed atomic copy of `count` 32-bit or 64-bit elements from `src_addr` to `dst_addr`.
RawAtomicCopy(dst_addr: u64, src_addr: u64, elem_bytes: u64, count: int) {
    if count <= 0 {
        return
    }
    unsafe "invariant: dst_addr and src_addr are elem_bytes-aligned (4 or 8) and both [dst_addr, dst_addr + count*elem_bytes) and [src_addr, src_addr + count*elem_bytes) lie inside committed live cell memory; established by: caller CheckCellAccess and overflow-checked bounds" {
        if elem_bytes == 8 {
            raw.AtomicCopy[u64](raw.FromAddr[u64](Trunc[uint](dst_addr)), raw.FromAddr[u64](Trunc[uint](src_addr)), count)
        } else if elem_bytes == 4 {
            raw.AtomicCopy[u32](raw.FromAddr[u32](Trunc[uint](dst_addr)), raw.FromAddr[u32](Trunc[uint](src_addr)), count)
        }
    }
}

// Atomically reads `word_count` 64-bit relaxed words from `base_addr + byte_off` into an aligned local buffer and
// returns `T` (used for seqlock and immutable trusted-record reads).
RawReadPlainWords[T: Plain, const BufWords: int](base_addr: u64, byte_off: u64, word_count: int): T {
    var buf: [BufWords]u64 = [0; BufWords]
    // INVARIANT trusted-raw-words: caller sized BufWords >= word_count + 2 and SizeOf[T]() <= word_count * 8.
    Assert(word_count >= 0 && word_count + 2 <= BufWords)
    aligned := u64(AlignAddr16(raw.Of(&buf[0])))
    var w := 0
    for w < word_count {
        // relaxed; ordered by caller's Acquire fence/load
        word := RawAtomicU64(base_addr +% byte_off +% (Trunc[u64](w) *% 8)).Load(atomic.Relaxed)
        RawWrite[u64](aligned +% (Trunc[u64](w) *% 8), word)
        w += 1
    }
    return RawRead[T](aligned)
}

// Writes `val` into an aligned local buffer and stores its `word_count` 64-bit relaxed words to `base_addr + byte_off`
// (used for seqlock and trusted-record publication before a Release fence/store).
RawWritePlainWords[T: Plain, const BufWords: int](base_addr: u64, byte_off: u64, val: T, word_count: int) {
    if word_count <= 0 {
        return
    }
    var buf: [BufWords]u64 = [0; BufWords]
    // INVARIANT trusted-raw-words: caller sized BufWords >= word_count + 2 and SizeOf[T]() <= word_count * 8.
    Assert(word_count + 2 <= BufWords)
    aligned := u64(AlignAddr16(raw.Of(&buf[0])))
    RawWrite[T](aligned, val)
    var w := 0
    for w < word_count {
        word := RawRead[u64](aligned +% (Trunc[u64](w) *% 8))
        // relaxed; published by caller's subsequent Release store/fence
        RawAtomicU64(base_addr +% byte_off +% (Trunc[u64](w) *% 8)).Store(word, atomic.Relaxed)
        w += 1
    }
}

// Byte-wise equality comparison of two `Plain` stack values `a` and `b`.
RawPlainBytesEqual[T: Plain](a: T, b: T): bool {
    n := SizeOf[T]()
    sa := RawSliceBytes[T](&a, u64(raw.Addr(raw.Of(&a))), n)
    sb := RawSliceBytes[T](&b, u64(raw.Addr(raw.Of(&b))), n)
    for i in 0..n {
        if sa[i] != sb[i] {
            return false
        }
    }
    return true
}

// Zeroes `word_count` 8-byte-aligned words starting at `base_addr` with plain stores.
RawZeroU64Words(base_addr: u64, word_count: u64) {
    var i: u64 = 0
    for i < word_count {
        RawWrite[u64](base_addr +% (i *% 8), 0)
        i = i +% 1
    }
}

// Zeroes `word_count` 8-byte-aligned words starting at `base_addr` with relaxed atomic stores.
RawZeroAtomicU64Words(base_addr: u64, word_count: int) {
    var w := 0
    for w < word_count {
        // relaxed; published by caller's subsequent Release store
        RawAtomicU64(base_addr +% (Trunc[u64](w) *% 8)).Store(0, atomic.Relaxed)
        w += 1
    }
}
