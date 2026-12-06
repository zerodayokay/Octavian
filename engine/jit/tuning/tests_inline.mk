// Why: Helios O2 inlining limits must stay at least as permissive as O1 limits across every dimension.
//
// What: unit test comparing InlineO2* constants against InlineO1* constants.
//
// How: asserts every O2 limit is >= the corresponding O1 limit and checks target count invariants.

test "L5-08 tuning: O2's inlining limits are at least O1's" {
    Assert(InlineO2CalleeBytes >= InlineO1CalleeBytes && InlineO2Depth >= InlineO1Depth)
    Assert(InlineO2TotalRatio >= InlineO1TotalRatio && InlineO2TotalBytes >= InlineO1TotalBytes)
    Assert(InlineO2Targets >= InlineO1Targets && InlineO1Targets == 1 && InlineO2Targets <= 4)
}
