// Why: The process-wide CodeMap needs a sorted range table shared across cluster installers without cross-task allocator ownership.
// What: InstRanges and its Reserve/Ensure/Merge/Unmerge operations over vm.CodeRange entries.
// How: Backs the table with an independent 64 MiB virtual reservation committed on demand under the range lock and performs O(add) backward-shift merges and rollbacks.

import oct_platform.vm
import std.raw

// The table's 64 MiB reservation (~2.8 million ranges), fitting within one third of the snapshot ring
// can always take (`vm.CodeMapAreaBytes`), so whatever the table holds can be published. Whole 64 KiB granules, as a
// reservation must be; address space only until used.
const InstRangeTableBytes: u64 = 67_108_864

// The size of one range in the table.
const InstRangeBytes: u64 = Trunc[u64](SizeOf[vm.CodeRange]())

// The table behind the lock: its reservation (none until the first install), base, ranges in use and bytes
// committed.
linear struct InstRanges {
    res: ?vm.Reservation
    base: u64
    n: int
    committed: u64
}

InstRanges.New(): InstRanges {
    return InstRanges(res: none, base: 0, n: 0, committed: 0)
}

InstRanges.Release(self) {
    InstRanges(res, base, n, committed) := self
    _ = base
    _ = n
    _ = committed
    if r := res {
        r.Release()
    }
}

// Makes room for `add` more ranges: reserves the table at the first call and commits whole pages up to it. False when
// the table is full or the OS refuses.
InstRanges.Ensure(mut self, add: int): bool {
    if add < 0 || add > Cast[int](InstRangeTableBytes / InstRangeBytes) - self.n {
        return false
    }
    need := Cast[u64](self.n + add) * InstRangeBytes
    if self.res.IsNone() {
        r := vm.Reservation.ReserveRegion(InstRangeTableBytes) else {
            return false
        }
        self.base = r.Base()
        var fresh: ?vm.Reservation = some(r)
        Swap(mut self.res, mut fresh)
        // The table had none (checked above), so `fresh` holds none.
        if old := fresh {
            old.Release()
        }
    }
    if need <= self.committed {
        return true
    }
    to := (need + vm.PageBytes - 1) & ~(vm.PageBytes - 1)
    if r := &self.res {
        r.Commit(self.committed, to - self.committed) else {
            return false
        }
        self.committed = to
        return true
    }
    return false
}

// The ranges in use, sorted by start. Precondition: the table is reserved (`Ensure` ran).
InstRanges.All(mut self): []vm.CodeRange from self {
    return self.Slots(self.n)[..]
}

// The first `n` slots of the table, `n` within its committed pages.
InstRanges.Slots(mut self, n: int): mut []vm.CodeRange from self {
    unsafe "invariant: [base, base + n * SizeOf[vm.CodeRange]()) lies in committed pages of the table's live reservation, 8-aligned, and only the holder of the range lock, which holds self, reads or writes them; established by: InstRanges.Ensure before every growth of n, and Merge's ensured count and All and Unmerge's use of self.n" {
        return raw.SliceMut(raw.FromAddr[vm.CodeRange](Trunc[uint](self.base)), n)
    }
}

// Merges `add`, sorted by start, into the table: one backward pass that moves only the ranges after the first new
// one's place, so a batch placed above every earlier range costs O(add). Precondition: `Ensure(add.Len())`.
InstRanges.Merge(mut self, add: []vm.CodeRange) {
    k := add.Len()
    if k == 0 {
        return
    }
    total := self.n + k
    var i := self.n - 1
    var j := k - 1
    var w := total - 1
    s := self.Slots(total)
    for j >= 0 {
        if i >= 0 && s[i].start >= add[j].start {
            s[w] = s[i]
            i -= 1
        } else {
            s[w] = add[j]
            j -= 1
        }
        w -= 1
    }
    self.n += k
}

// Undo Merge after a refused publication. On equal starts, Merge put the new range before the old one.
InstRanges.Unmerge(mut self, add: []vm.CodeRange) {
    s := self.Slots(self.n)
    var i := 0
    var j := 0
    for r in s {
        if j < add.Len() && r.start == add[j].start {
            j += 1
        } else {
            s[i] = r
            i += 1
        }
    }
    self.n = i
}
