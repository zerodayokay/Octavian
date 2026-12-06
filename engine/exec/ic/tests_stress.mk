// Why: concurrent StubTable.Append writers and lock-free readers on dedicated carriers must never lose, duplicate, or tear stub records.
// What: StressParam, StressWriterRun, StressReaderRun, carrier wrappers, and a multi-carrier append/read stress test.
// How: spawns 8 writer carriers appending 1,000 stubs each to one shared head while 2 reader carriers continuously validate every reachable stub.

import std.atomic
import std.runtime

const StressWriters: int = 8
const StressStubsPerWriter: int = 1000
const StressReaders: int = 2
/// No chain limit: the stress checks the compare-and-swap, not the attach function's limit.
const NoLimit: u32 = 0xFFFF_FFFF

/// A stub's identity in its first param: the writer in the high half, its sequence number in the low half.
StressParam(writer: int, seq: int): u64 {
    return (Cast[u64](writer) << 32) | Cast[u64](seq)
}

StressWriterRun(t: &StubTable, head: &atomic.Atomic[u32], writer: int, done: &atomic.Atomic[u32], errors: &atomic.Atomic[u32]) {
    for seq in 0..StressStubsPerWriter {
        if AppendOne(t, head, Trunc[u16](writer), StressParam(writer, seq), NoLimit) < i64(FirstStub) {
            // relaxed; pairs with the acquire in the test's final check, after the scope joins every task
            _ = errors.FetchAdd(1, atomic.Relaxed)
        }
    }
    // release; pairs with the acquire in StressReaderRun, which stops once every writer is done
    _ = done.FetchAdd(1, atomic.Release)
}

/// Walks the chain from its acquire-loaded head until the writers end: every record it reaches is a whole stub of
/// the table's kind written by a known writer.
StressReaderRun(t: &StubTable, head: &atomic.Atomic[u32], done: &atomic.Atomic[u32], errors: &atomic.Atomic[u32]) {
    for {
        // acquire; pairs with the release FetchAdd in StressWriterRun
        finished := done.Load(atomic.Acquire) == Trunc[u32](StressWriters)
        var cur := LoadHead(head)
        var hops := 0
        for IsStubIndex(cur) && hops <= StressWriters * StressStubsPerWriter {
            r := t.Record(cur)
            writer := r.Param(0) >> 32
            if r.kind != StubKindGet || r.param_count != 1 || writer >= Cast[u64](StressWriters) || u64(r.case_id) != writer {
                // relaxed; pairs with the acquire in the test's final check, after the scope joins every task
                _ = errors.FetchAdd(1, atomic.Relaxed)
            }
            cur = r.next
            hops += 1
        }
        if finished {
            return
        }
    }
}

StressWriterCarrier(d_io: Io, t: &StubTable, head: &atomic.Atomic[u32], writer: int, done: &atomic.Atomic[u32], errors: &atomic.Atomic[u32]) {
    scope s := d_io.Scope() {
        s.go StressWriterRun(t, head, writer, done, errors)
    }
}

StressReaderCarrier(d_io: Io, t: &StubTable, head: &atomic.Atomic[u32], done: &atomic.Atomic[u32], errors: &atomic.Atomic[u32]) {
    scope s := d_io.Scope() {
        s.go StressReaderRun(t, head, done, errors)
    }
}

test "IC side tables: eight tasks appending to one chain at once lose no stub, and readers only see whole stubs (CT7.7)" (sys: &System) {
    var t := StubTable.New(StubKindGet, 8192, 16384) else {
        Assert(false)
        return
    }
    head := atomic.Atomic[u32].New(GenericStub)
    done := atomic.Atomic[u32].New(0)
    errors := atomic.Atomic[u32].New(0)
    scope s := sys.io.Scope() {
        for w in 0..StressWriters {
            s.go StressWriterCarrier(runtime.Dedicated(sys.io), &t, &head, w, &done, &errors)
        }
        for _ in 0..StressReaders {
            s.go StressReaderCarrier(runtime.Dedicated(sys.io), &t, &head, &done, &errors)
        }
    }
    // acquire; pairs with the relaxed FetchAdds of the tasks the scope joined
    Assert(errors.Load(atomic.Acquire) == 0)

    // Every stub is on the chain exactly once: count each (writer, seq) and the chain's length.
    var seen: [StressWriters * StressStubsPerWriter]bool = [false; StressWriters * StressStubsPerWriter]
    var last: [StressWriters]int = [StressStubsPerWriter; StressWriters]
    var cur := LoadHead(&head)
    var len := 0
    for IsStubIndex(cur) && len <= StressWriters * StressStubsPerWriter {
        r := t.Record(cur)
        writer := Trunc[int](r.Param(0) >> 32)
        seq := Trunc[int](r.Param(0) & 0xFFFF_FFFF)
        Assert(writer < StressWriters && seq < StressStubsPerWriter)
        slot := writer * StressStubsPerWriter + seq
        Assert(!seen[slot])
        seen[slot] = true
        // Each writer's own stubs appear newest first: the chain grows only at its head.
        Assert(seq < last[writer])
        last[writer] = seq
        len += 1
        cur = r.next
    }
    Assert(cur == GenericStub && len == StressWriters * StressStubsPerWriter)
    for b in seen {
        Assert(b)
    }
    // Racing appends relink and retry; none is retired or orphaned.
    Assert(t.RetiredCount() == 0)
    Assert(t.Release() == 0)
}
