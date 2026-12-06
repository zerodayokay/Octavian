// Why: object, element, and string tuning constants must satisfy power-of-two, non-overflow, and ordering invariants.
// What: tests checking power-of-two mask sizes, slack-tracking bounds, dictionary/elements limits, and string limits.
// How: asserts invariants directly on constants exported by oct_object.tuning.

test "object tuning: masked sizes are powers of two, and slack tracking starts within the inline limit" {
    Assert(Layer() == 1)
    Assert(ProtoLookupCacheCap > 0 && (ProtoLookupCacheCap & (ProtoLookupCacheCap - 1)) == 0)
    Assert(InitialDescriptorCap > 0 && (InitialDescriptorCap & (InitialDescriptorCap -% 1)) == 0)
    Assert(SlackInitialInlineCap <= MaxInlineCap && SlackTrackingAllocCount > 0 && OverflowMinGrowCap > 0)
}

test "object tuning: dictionary and elements targets are in range" {
    // The table of a dictionary object holds at least its chain, and S16 sends some objects to dictionary mode.
    Assert(DictMaxChainProperties > 0 && DictMaxChildren > 0 && DictPrototypeLayoutChanges > 0 && StressDictionaryEvery > 1)
    // E9's largest capacity is a power of two below 2^31, so a capacity and an index past it never wrap a u32 sum.
    Assert((ElementsMaxStoreCapacity & (ElementsMaxStoreCapacity -% 1)) == 0 && ElementsMaxStoreCapacity < 0x8000_0000)
    Assert(ElementsSparseDensityDen > 1 && ElementsUndictionaryDensityDen > 0 && ElementsShrinkDivisor > 1)
    Assert(ElementsGrowthShift > 0 && ElementsGrowthShift < 32 && ElementsMinGrowCap > 0)
}

test "object tuning: string targets are in range (T10, T11, T13)" {
    // T10: three bytes per unit at most, so the byte length stays below 2^32.
    Assert(StringMaxUnits *% 3 < 0x1_0000_0000)
    // T13: `CrumbStride` is `1 << CrumbShift`, a power of two of at least 2 that a 32-bit unit count can reach.
    Assert(CrumbShift > 0 && CrumbShift < 32)
    // T11: a rope is at least 13 bytes (like V8 ConsString), a slice at least 32, and a rope depth fits below u16 max.
    Assert(RopeMinBytes >= 13 && SliceMinBytes >= 32 && MaxRopeDepth > 0 && MaxRopeDepth < 65535 && FlatInlineMaxBytes > 0)
}
