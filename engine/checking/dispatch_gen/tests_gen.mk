// Why: generated dispatch_gen exports must expose the checking sentinel and cover non-default shape ids.
// What: test verifying Layer, DispatchSentinel, and OtherShapeLoops coverage of tuning dispatch ids.
// How: checks that OtherShapeLoops returns a loop for every shape except DefaultDispatchId and none for out-of-range ids.

import oct_front.tuning

test "dispatch_gen: layer witness, W5 sentinel, and a loop for exactly the non-default shapes" {
    Assert(Layer() == 1)
    Assert(DispatchSentinel == "OCT_CHECKING_DISPATCH_W5_RAY_FALLBACK_ONLY")
    for id in [tuning.DispatchS, tuning.DispatchT4, tuning.DispatchT4p, tuning.DispatchT6] {
        Assert(OtherShapeLoops(id).IsSome() == (id != tuning.DefaultDispatchId))
    }
    Assert(OtherShapeLoops(-1).IsNone() && OtherShapeLoops(4).IsNone())
}
