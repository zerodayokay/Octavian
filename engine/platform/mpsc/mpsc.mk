// Why: Provides a thread-safe multi-producer, single-consumer FIFO queue usable from both Mk tasks and foreign OS threads without `unsafe impl`.
// What: `Layer`, `PopResult`, and `Queue[T]` (`New`, `Push`, `Pop`, `CloseEach`, `Close`).
// How: Protects a power-of-two ring buffer allocated on the process `&Heap` behind `std.atomic.Spin[MpscRing]`, keeping `MpscRing` plain (`uint`/`int` fields) so `Queue[T: Send]` is `Send + Share`.

import oct_base.bits
import std.atomic
import std.raw

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + bits.Layer()
}

/// Result of a non-blocking Pop on a Queue.
export enum PopResult[T] {
    /// Queue is empty.
    Empty
    /// Contending producer or consumer in progress; caller should retry/yield.
    InProgress
    /// An item was popped in FIFO-per-producer order.
    Item(val: T)
}

const RingMinCap: int = 4
const RingMaxBytes: int = 0x3FFF_FFFF_FFFF_FFFF
const RingZeroSizeCap: int = 0x4000_0000_0000_0000

// Plain, non-carrier ring descriptor owned exclusively behind Queue.inner's spin lock.
// Holding only `uint`/`int` fields keeps `atomic.Spin[MpscRing]` automatically `Send + Share`
// with zero `unsafe impl` blocks and `LoanInterior == false` (using raw addresses over
// the process heap).
struct MpscRing {
    buf_addr: uint
    head: int
    len: int
    cap: int
}

/// Multi-producer, single-consumer FIFO queue over `std.atomic.Spin[MpscRing]`.
/// Linear: end with Close or CloseEach. Automatically Send and Share across tasks and foreign OS threads
/// when `T: Send`.
///
/// Caller lifetime precondition: items pushed into a `Queue[T]` must not carry borrows shorter than the
/// `Queue` (all Octavian queues hold static process-heap-backed messages: `InboxEnvelope`, `SvcPacket`,
/// `BlockingRequest`, `BlockingOutcome`, and `BridgePacket`).
export linear view struct Queue[T: Send] {
    heap: &Heap
    inner: atomic.Spin[MpscRing] // lock MpscQueue ring lock
}

// Grows `r`'s power-of-two ring buffer to `new_cap` (`new_cap > r.cap`), or frees it when `new_cap == 0`
// (`r.len == 0` required). On OOM, leaves `r` completely unchanged so the caller retains ownership of its item.
RingResize[T](r: mut MpscRing, a: &Alloc, new_cap: int): OutOfMemory!void {
    elem_size := SizeOf[T]()
    elem_align := AlignOf[T]()
    if new_cap > 0 && elem_size == 0 {
        if r.cap >= RingZeroSizeCap {
            fail OutOfMemory
        }
        r.cap = RingZeroSizeCap
        return
    }
    if new_cap > 0 && (new_cap <= r.cap || new_cap > RingMaxBytes / elem_size) {
        fail OutOfMemory
    }
    new_bytes := new_cap * elem_size
    old_bytes := r.cap * elem_size
    unsafe "invariant: caller holds Queue.inner lock or exclusive Close ownership; when new_cap == 0, r.len == 0 and old static-Heap buffer is freed once; when new_cap > 0, new_bytes <= RingMaxBytes is allocated from static Heap a aligned to AlignOf[T]() and existing r.len live T values in [r.head .. wrap) are bitwise-relocated once before freeing the old buffer; established by: Queue.Push lock, Close/CloseEach drain, power-of-two cap, and null check before moving" {
        if new_cap == 0 {
            if r.buf_addr != 0 && old_bytes > 0 {
                a.FreeBytes(raw.FromAddr[u8](r.buf_addr), old_bytes, elem_align)
            }
            r.buf_addr = 0
            r.head = 0
            r.cap = 0
            return
        }
        new_p := a.Bytes(new_bytes, elem_align)
        if raw.IsNull(new_p) {
            fail OutOfMemory
        }
        if r.len > 0 && r.buf_addr != 0 {
            old_p := raw.FromAddr[u8](r.buf_addr)
            first := if r.head + r.len <= r.cap { r.len } else { r.cap - r.head }
            first_bytes := first * elem_size
            raw.Copy[u8](new_p, raw.Offset(old_p, r.head * elem_size), first_bytes)
            second := r.len - first
            if second > 0 {
                raw.Copy[u8](raw.Offset(new_p, first_bytes), old_p, second * elem_size)
            }
        }
        if r.buf_addr != 0 && old_bytes > 0 {
            a.FreeBytes(raw.FromAddr[u8](r.buf_addr), old_bytes, elem_align)
        }
        r.buf_addr = raw.Addr(new_p)
        r.head = 0
        r.cap = new_cap
    }
}

// Writes `item` into the tail slot of `r` and advances `r.len`. Precondition: `r.len < r.cap`, lock held.
RingWriteSlot[T](r: mut MpscRing, item: T) {
    slot_idx := (r.head + r.len) & (r.cap - 1)
    r.len += 1
    unsafe "invariant: caller holds Queue.inner lock exclusively, slot_idx < r.cap addresses an uninitialized AlignOf[T]()-aligned slot in r.buf_addr (or ZST), and caller upholds the Queue lifetime precondition (no borrows shorter than Queue); established by: RingResize capacity check and Queue.Push contract" {
        if SizeOf[T]() > 0 {
            slot := raw.Offset(raw.FromAddr[T](r.buf_addr), slot_idx)
            raw.Write[T](slot, item)
        } else {
            raw.Forget[T](item)
        }
    }
}

// Reads and removes the head slot of `r`. Precondition: `r.len > 0`, lock held or exclusive in CloseEach.
RingReadSlot[T](r: mut MpscRing): T {
    idx := r.head
    r.head = (r.head + 1) & (r.cap - 1)
    r.len -= 1
    unsafe "invariant: caller holds Queue.inner lock or consumed Queue exclusively, idx < r.cap held one initialized live T written by RingWriteSlot and never read again; established by: r.len > 0 check and FIFO head/len bookkeeping" {
        if SizeOf[T]() > 0 {
            slot := raw.Offset(raw.FromAddr[T](r.buf_addr), idx)
            return raw.Read[T](slot)
        }
        return raw.Read[T](raw.FromAddr[T](Cast[uint](AlignOf[T]())))
    }
}

/// Allocates and initializes an empty MPSC Queue backed by the process heap `h`.
/// Using `h.Alloc()` guarantees thread-safe allocation from both Mk tasks and foreign OS threads.
export Queue[T].New(h: &Heap): OutOfMemory!Queue[T] {
    return Queue[T](
        heap: h,
        inner: atomic.Spin[MpscRing].New(MpscRing(buf_addr: 0, head: 0, len: 0, cap: 0)),
    )
}

/// Enqueues `item` from any producer (Mk task or foreign OS thread) in amortized O(1) time.
/// Never suspends a task and holds the spin lock only for an O(1) ring-buffer push.
/// On `OutOfMemory`, the queue is unchanged and the caller retains ownership of `item`.
export Queue[T].Push(&self, item: T): OutOfMemory!void {
    var g := self.inner.Lock()
    defer g.Unlock()
    r := g.Mut()
    if r.len == r.cap {
        next_cap := if r.cap == 0 { RingMinCap } else { r.cap * 2 }
        try RingResize[T](r, self.heap.Alloc(), next_cap)
    }
    RingWriteSlot[T](r, item)
}

/// Pops one item in FIFO order without blocking on empty.
/// Safe under concurrent callers; never races or double-pops.
export Queue[T].Pop(&self): PopResult[T] {
    var g := self.inner.Lock()
    defer g.Unlock()
    r := g.Mut()
    if r.len == 0 {
        return PopResult[T].Empty
    }
    return PopResult[T].Item(val: RingReadSlot[T](r))
}

/// Drains any unconsumed items through `release` and frees the queue's ring buffer.
export Queue[T].CloseEach(self, const release: fn(T)) {
    Queue(heap, inner) := self
    var r := inner.Into()
    for r.len > 0 {
        release(RingReadSlot[T](mut r))
    }
    RingResize[T](mut r, heap.Alloc(), 0) else {}
}

/// Frees an empty queue's ring buffer; panics if items remain (use `CloseEach` to drain unconsumed items).
export Queue[T].Close(self) {
    Queue(heap, inner) := self
    var r := inner.Into()
    // INVARIANT MPSC-CLOSE-EMPTY: callers drain all items or call CloseEach before Close so linear values never leak.
    Assert(r.len == 0)
    RingResize[T](mut r, heap.Alloc(), 0) else {}
}
