import std.atomic

// Lock-free, allocation-free, double-buffered PC trap-site table (`plan/W1.md`, `L-677`).
// Writers serialize on `ClaimLock` (same leaf writer lock as `claim.mk`, never acquired by `Filter`),
// stage the next sorted table into the inactive bank of `TableWords`, publish the new `(gen, bank, len)`
// word with `SeqCst`, and drain active readers on the retired bank. Readers (`LookupTrapSite`, called
// inside `Filter`) pin the active bank with a Dekker `SeqCst` handshake and binary-search it in O(log N)
// without taking any lock or spinning on any writer — even if the faulting thread itself held `ClaimLock`.

/// Wasm / JIT hardware-trap kinds delivered to the registered trap handler in `rax` (reg 0).
export enum TrapKind: u8 {
    None = 0
    OutOfBounds = 1
    Unreachable = 2
    IntDivByZero = 3
    IntOverflow = 4
    InvalidConversion = 5
    IndirectCallTypeMismatch = 6
    IndirectCallNull = 7
    StackOverflow = 8
    TableOutOfBounds = 9
}

/// One registered hardware-trap redirect site: a faulting instruction PC in JIT code and its recovery handler PC.
export struct TrapSite {
    /// Instruction PC inside JIT code that may raise a hardware trap.
    export fault_pc: u64
    /// Recovery handler PC to resume execution at when `fault_pc` traps.
    export handler_pc: u64
    /// Non-zero `TrapKind` code delivered in register 0 (`rax` on x86-64).
    export kind: u8
}

// Active double-buffer metadata: bits 0..31 = entry count (`0..=TrapTableCap`),
// bit 32 = active bank (`0` or `1`), bits 33..63 = monotonic 31-bit generation counter.
var TrapActiveMeta: atomic.Atomic[u64] = atomic.Atomic[u64].New(0)

// Per-bank active reader pin counts so a writer never overwrites a bank while a concurrent lookup reads it.
var TrapReaders0: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)
var TrapReaders1: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)

TrapBankReaders(bank: int): &atomic.Atomic[u32] {
    return if bank == 0 { &TrapReaders0 } else { &TrapReaders1 }
}

TrapReadSlot(bank: int, idx: int): TrapSite {
    // relaxed; caller holds ClaimLock over this stable bank
    fpc := TrapSiteFaultPc(bank, idx).Load(atomic.Relaxed)
    // relaxed; caller holds ClaimLock over this stable bank
    hpc := TrapSiteHandlerPc(bank, idx).Load(atomic.Relaxed)
    // relaxed; caller holds ClaimLock over this stable bank
    kind := Trunc[u8](TrapSiteKind(bank, idx).Load(atomic.Relaxed))
    return TrapSite(fault_pc: fpc, handler_pc: hpc, kind: kind)
}

TrapWriteSlot(bank: int, idx: int, site: TrapSite) {
    // relaxed; writer holds ClaimLock and owns this unpublished scratch bank exclusively
    TrapSiteFaultPc(bank, idx).Store(site.fault_pc, atomic.Relaxed)
    // relaxed; writer holds ClaimLock and owns this unpublished scratch bank exclusively
    TrapSiteHandlerPc(bank, idx).Store(site.handler_pc, atomic.Relaxed)
    // relaxed; writer holds ClaimLock and owns this unpublished scratch bank exclusively
    TrapSiteKind(bank, idx).Store(u64(site.kind), atomic.Relaxed)
}

DrainTrapBank(bank: int) {
    // seq_cst; pairs with the seq_cst FetchAdd and release FetchSub on TrapReaders in LookupTrapSite
    for TrapBankReaders(bank).Load(atomic.SeqCst) != 0 {
        atomic.Pause()
    }
}

PublishTrapBank(cur_bank: int, dst_bank: int, cur_gen: u64, new_len: int) {
    next_gen := (cur_gen +% 1) & 0x7FFF_FFFF
    meta := (next_gen << 33) | (Cast[u64](dst_bank) << 32) | Cast[u64](new_len)
    // seq_cst; pairs with the seq_cst loads of TrapActiveMeta and FetchAdd on TrapReaders in LookupTrapSite
    TrapActiveMeta.Store(meta, atomic.SeqCst)
    DrainTrapBank(cur_bank)
}

// Sifts index `root_in` down within max-heap `[0..end)` stored at `bank[base..]`.
TrapSiftDown(bank: int, base: int, root_in: int, end: int) {
    var root := root_in
    for {
        left := root * 2 + 1
        if left >= end {
            break
        }
        var largest := root
        // relaxed; writer holds ClaimLock and owns this unpublished scratch bank exclusively
        var largest_pc := TrapSiteFaultPc(bank, base + largest).Load(atomic.Relaxed)
        // relaxed; writer holds ClaimLock and owns this unpublished scratch bank exclusively
        left_pc := TrapSiteFaultPc(bank, base + left).Load(atomic.Relaxed)
        if left_pc > largest_pc {
            largest = left
            largest_pc = left_pc
        }
        right := left + 1
        if right < end {
            // relaxed; writer holds ClaimLock and owns this unpublished scratch bank exclusively
            right_pc := TrapSiteFaultPc(bank, base + right).Load(atomic.Relaxed)
            if right_pc > largest_pc {
                largest = right
            }
        }
        if largest == root {
            break
        }
        a := TrapReadSlot(bank, base + root)
        b := TrapReadSlot(bank, base + largest)
        TrapWriteSlot(bank, base + root, b)
        TrapWriteSlot(bank, base + largest, a)
        root = largest
    }
}

// In-place O(K log K) heapsort (O(K) fast path when already sorted) over `bank[base..base + count)`.
TrapSortScratch(bank: int, base: int, count: int) {
    if count <= 1 {
        return
    }
    var sorted := true
    // relaxed; writer holds ClaimLock and owns this unpublished scratch bank exclusively
    var prev := TrapSiteFaultPc(bank, base).Load(atomic.Relaxed)
    for i in 1..count {
        // relaxed; writer holds ClaimLock and owns this unpublished scratch bank exclusively
        cur := TrapSiteFaultPc(bank, base + i).Load(atomic.Relaxed)
        if cur < prev {
            sorted = false
            break
        }
        prev = cur
    }
    if sorted {
        return
    }
    var start := (count - 2) >> 1
    for {
        TrapSiftDown(bank, base, start, count)
        if start == 0 {
            break
        }
        start -= 1
    }
    var end := count - 1
    for end > 0 {
        a := TrapReadSlot(bank, base)
        b := TrapReadSlot(bank, base + end)
        TrapWriteSlot(bank, base, b)
        TrapWriteSlot(bank, base + end, a)
        TrapSiftDown(bank, base, 0, end)
        end -= 1
    }
}

/// Registers a sorted or unsorted batch of hardware-trap redirect sites into the lock-free trap table.
/// Rejects zero `fault_pc`, zero `handler_pc`, `TrapKind.None` (0), duplicate `fault_pc` (within `sites`
/// or already registered), or overflow past `TrapTableCap`, leaving the active table unchanged on failure.
export RegisterTrapSites(sites: []TrapSite): bool {
    k := sites.Len()
    if k == 0 {
        return true
    }
    for s in sites {
        if s.fault_pc == 0 || s.handler_pc == 0 || s.kind == 0 {
            return false
        }
    }
    var g := ClaimLock.Lock()
    defer g.Unlock()
    // relaxed; TrapActiveMeta changes only under ClaimLock, which this task holds
    cur_meta := TrapActiveMeta.Load(atomic.Relaxed)
    cur_len := Cast[int](cur_meta & 0xFFFF_FFFF)
    cur_bank := Cast[int]((cur_meta >> 32) & 1)
    cur_gen := cur_meta >> 33
    if k > TrapTableCap - cur_len {
        return false
    }
    dst_bank := cur_bank ^ 1
    DrainTrapBank(dst_bank)
    // Stage incoming sites into the upper scratch tail of dst_bank, sort, and verify uniqueness.
    tail := TrapTableCap - k
    for i in 0..k {
        TrapWriteSlot(dst_bank, tail + i, sites[i])
    }
    TrapSortScratch(dst_bank, tail, k)
    for i in 1..k {
        // relaxed; writer holds ClaimLock and owns dst_bank exclusively
        prev_pc := TrapSiteFaultPc(dst_bank, tail + i - 1).Load(atomic.Relaxed)
        // relaxed; writer holds ClaimLock and owns dst_bank exclusively
        cur_pc := TrapSiteFaultPc(dst_bank, tail + i).Load(atomic.Relaxed)
        if cur_pc == prev_pc {
            return false
        }
    }
    // Two-way merge cur_bank[0..cur_len) and dst_bank[tail..TrapTableCap) into dst_bank[0..cur_len + k).
    // Since cur_len <= tail, write cursor `out = i + j` never overtakes unread tail cursor `tail + j`.
    var i := 0
    var j := 0
    var out := 0
    for i < cur_len && j < k {
        // relaxed; cur_bank is immutable while ClaimLock is held
        a_pc := TrapSiteFaultPc(cur_bank, i).Load(atomic.Relaxed)
        // relaxed; writer holds ClaimLock and owns dst_bank exclusively
        b_pc := TrapSiteFaultPc(dst_bank, tail + j).Load(atomic.Relaxed)
        if a_pc == b_pc {
            return false
        }
        if a_pc < b_pc {
            TrapWriteSlot(dst_bank, out, TrapReadSlot(cur_bank, i))
            i += 1
        } else {
            TrapWriteSlot(dst_bank, out, TrapReadSlot(dst_bank, tail + j))
            j += 1
        }
        out += 1
    }
    for i < cur_len {
        TrapWriteSlot(dst_bank, out, TrapReadSlot(cur_bank, i))
        i += 1
        out += 1
    }
    for j < k {
        if out != tail + j {
            TrapWriteSlot(dst_bank, out, TrapReadSlot(dst_bank, tail + j))
        }
        j += 1
        out += 1
    }
    PublishTrapBank(cur_bank, dst_bank, cur_gen, cur_len + k)
    return true
}

/// Removes all registered trap sites with `fault_pc` in `[start_pc, end_pc)` and returns the count removed.
/// Swaps the double-buffered active bank atomically and drains active readers on the retired bank before returning.
export UnregisterTrapRange(start_pc: u64, end_pc: u64): u32 {
    if end_pc <= start_pc {
        return 0
    }
    var g := ClaimLock.Lock()
    defer g.Unlock()
    // relaxed; TrapActiveMeta changes only under ClaimLock, which this task holds
    cur_meta := TrapActiveMeta.Load(atomic.Relaxed)
    cur_len := Cast[int](cur_meta & 0xFFFF_FFFF)
    if cur_len == 0 {
        return 0
    }
    cur_bank := Cast[int]((cur_meta >> 32) & 1)
    cur_gen := cur_meta >> 33
    dst_bank := cur_bank ^ 1
    DrainTrapBank(dst_bank)
    var out := 0
    var removed: u32 = 0
    for i in 0..cur_len {
        // relaxed; cur_bank is immutable while ClaimLock is held
        pc := TrapSiteFaultPc(cur_bank, i).Load(atomic.Relaxed)
        if pc >= start_pc && pc < end_pc {
            removed = removed +% 1
        } else {
            TrapWriteSlot(dst_bank, out, TrapReadSlot(cur_bank, i))
            out += 1
        }
    }
    if removed == 0 {
        return 0
    }
    PublishTrapBank(cur_bank, dst_bank, cur_gen, out)
    return removed
}

/// Looks up `pc` in the active sorted trap-site bank without locks or allocations (safe inside `Filter`).
/// Uses a Dekker `SeqCst` pin on the active bank so readers never spin on a writer lock or see torn entries.
export LookupTrapSite(pc: u64): ?TrapSite {
    if pc == 0 {
        return none
    }
    for {
        // seq_cst; pairs with the seq_cst store in PublishTrapBank
        meta := TrapActiveMeta.Load(atomic.SeqCst)
        len := Cast[int](meta & 0xFFFF_FFFF)
        if len == 0 {
            return none
        }
        bank := Cast[int]((meta >> 32) & 1)
        // seq_cst; pairs with the seq_cst drain load in DrainTrapBank
        _ = TrapBankReaders(bank).FetchAdd(1, atomic.SeqCst)
        // seq_cst; pairs with the seq_cst store in PublishTrapBank to confirm bank stayed active
        confirm := TrapActiveMeta.Load(atomic.SeqCst)
        if confirm != meta {
            // release; pairs with the seq_cst drain load in DrainTrapBank
            _ = TrapBankReaders(bank).FetchSub(1, atomic.Release)
            continue
        }
        var lo := 0
        var hi := len
        var found: ?TrapSite = none
        for lo < hi {
            mid := lo + ((hi - lo) >> 1)
            // relaxed; ordered after TrapActiveMeta seq_cst load and pinned by TrapReaders(bank)
            mid_pc := TrapSiteFaultPc(bank, mid).Load(atomic.Relaxed)
            if mid_pc == pc {
                // relaxed; ordered after TrapActiveMeta seq_cst load and pinned by TrapReaders(bank)
                handler := TrapSiteHandlerPc(bank, mid).Load(atomic.Relaxed)
                // relaxed; ordered after TrapActiveMeta seq_cst load and pinned by TrapReaders(bank)
                kind := Trunc[u8](TrapSiteKind(bank, mid).Load(atomic.Relaxed))
                found = some(TrapSite(fault_pc: mid_pc, handler_pc: handler, kind: kind))
                break
            }
            if mid_pc < pc {
                lo = mid + 1
            } else {
                hi = mid
            }
        }
        // release; pairs with the seq_cst drain load in DrainTrapBank
        _ = TrapBankReaders(bank).FetchSub(1, atomic.Release)
        return found
    }
}

/// Returns the number of trap sites currently published in the active bank.
export TrapSiteCount(): u32 {
    // acquire; pairs with the seq_cst store in PublishTrapBank
    return Trunc[u32](TrapActiveMeta.Load(atomic.Acquire) & 0xFFFF_FFFF)
}

/// Removes all registered trap sites by publishing an empty bank (intended for tests and teardown).
export ClearTrapSites() {
    var g := ClaimLock.Lock()
    defer g.Unlock()
    // relaxed; TrapActiveMeta changes only under ClaimLock, which this task holds
    cur_meta := TrapActiveMeta.Load(atomic.Relaxed)
    cur_len := Cast[int](cur_meta & 0xFFFF_FFFF)
    if cur_len == 0 {
        return
    }
    cur_bank := Cast[int]((cur_meta >> 32) & 1)
    cur_gen := cur_meta >> 33
    dst_bank := cur_bank ^ 1
    DrainTrapBank(dst_bank)
    PublishTrapBank(cur_bank, dst_bank, cur_gen, 0)
}
