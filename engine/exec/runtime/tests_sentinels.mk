// Why: every fast throw helper must return word.Exc and record its matching ErrorKind
// placeholder in cx.pending without allocating.
// What: unit test verifying PlaceholderKind and Throw* sentinel behavior.
// How: invokes ThrowTypeError, ThrowRangeError, ThrowReferenceError, ThrowSyntaxError,
// and InternalError and checks word.IsSentinel and cx.pending.

import oct_heap.roots
import oct_heap.trusted
import oct_heap.word

// True iff `w` is EXC, which the one-compare test sees, and `kind`'s error is pending (CT9.1).
Threw(h: &roots.Heap, w: word.Value, kind: ErrorKind): bool {
    if w != word.Exc || !word.IsSentinel(w) {
        return false
    }
    if k := PlaceholderKind(h.Cx().pending) {
        return k == kind
    }
    return false
}

test "CT9.1: every throw helper returns EXC and sets cx.pending to its kind" {
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var c := blk.Split()
    var h := roots.Heap.Of(mut c)
    w1 := ThrowTypeError(mut h, "t")
    Assert(Threw(&h, w1, ErrorKind.TypeError))
    w2 := ThrowRangeError(mut h, "r")
    Assert(Threw(&h, w2, ErrorKind.RangeError))
    w3 := ThrowReferenceError(mut h, "x")
    Assert(Threw(&h, w3, ErrorKind.ReferenceError))
    w4 := ThrowSyntaxError(mut h, "s")
    Assert(Threw(&h, w4, ErrorKind.SyntaxError))
    w5 := InternalError(mut h)
    Assert(Threw(&h, w5, ErrorKind.Internal))
    // Each kind's placeholder names that kind and no other, and an ordinary value names no kind.
    kinds := [ErrorKind.TypeError, ErrorKind.RangeError, ErrorKind.ReferenceError, ErrorKind.SyntaxError, ErrorKind.Internal]
    for k in kinds {
        Assert(PlaceholderKind(PlaceholderError(k)).Must() == k)
    }
    Assert(PlaceholderKind(word.BoxInt32(7)).IsNone() && PlaceholderKind(word.Undefined).IsNone())
}
