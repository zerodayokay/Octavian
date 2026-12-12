// Why: A host can hold a value between script entries while the nursery moves.
// What: Strong root reachability, replacement and slot reuse for the public Mk API.
// How: Keep an object through a full collection and try an expired handle after recycling it.

import oct_heap.halo
import oct_heap.word

BodyHostPins(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref
    value := w.Eval("input.js", "({ price: 42 })") else {
        p.Check(false)
        return
    }
    initial := w.ActivePinnedRootCount()
    pin := w.PinValue(value) else {
        p.Check(false)
        return
    }
    p.Check(w.ActivePinnedRootCount() == initial + 1)
    before := w.CollectionCount()
    w.RequestFullCollection()
    _ = w.Eval("tick.js", "for (let i = 0; i < 1000; ++i) {}") else {
        p.Check(false)
        return
    }
    p.Check(w.CollectionCount() > before)
    price := w.GetPropertyNamed(w.PinnedValue(pin), "price") else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(price) && word.UnboxInt32(price) == 42)
    p.Check(w.ReplacePinnedValue(pin, word.True))
    p.Check(w.PinnedValue(pin) == word.True)
    p.Check(w.ReleasePin(pin))

    next := w.PinValue(word.False) else {
        p.Check(false)
        return
    }
    p.Check(Trunc[u32](next) == Trunc[u32](pin) && next != pin)
    p.Check(w.PinnedValue(pin) == word.Undefined)
    p.Check(!w.ReplacePinnedValue(pin, word.True))
    p.Check(!w.ReleasePin(pin))
    p.Check(w.PinnedValue(next) == word.False)
    p.Check(w.ReleasePin(next))
    p.Check(w.ActivePinnedRootCount() == initial)
    p.Check((w.VerifyHeap() else { 1 }) == 0)
}

test "host pins track moved objects and reject recycled handles" (sys: &System) {
    Assert(RunO13Embed(sys, halo.StressVerifyHeap, false, false, BodyHostPins))
}
