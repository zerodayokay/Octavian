// Why: Verifies the default interpreter dispatch shape configuration and distinctness of dispatch shape identifiers.
// What: Unit test asserting `Layer()`, `DefaultDispatch == DispatchShape.T4`, `DefaultDispatchId == DispatchT4`, and unique IDs.
// How: Checks compile-time constants directly without allocating.

test "oct_front.tuning default dispatch shape is T4 ($pnone threaded become)" {
    Assert(Layer() == 1)
    Assert(DefaultDispatch == DispatchShape.T4)
    Assert(DefaultDispatchId == DispatchT4)
    Assert(DispatchS != DispatchT4)
    Assert(DispatchT4 != DispatchT4p)
    Assert(DispatchT4p != DispatchT6)
}
