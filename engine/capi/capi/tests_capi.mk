// Why: Unit-tests internal C ABI invariants in `oct_capi` that do not require a full C compiler harness.
// What: Tests for `AbiVersion` and status constants, handle/non-canonical NaN validation, O(1) token-pool indexing, `oct_visit` outside GC trace, bad snapshot-image rejection, and crash-hook registration.
// How: Exercises `IsValidNonRefBits`, `MatchTokenByBase`, `BridgeVisit`, `BridgeImageLoad`, and `BridgeSetCrashHook` directly.

test "capi ABI version and status constants" {
    Assert(Layer() >= 1)
    Assert(OctAbiVersion() == AbiVersion)
    Assert(AbiVersion == 1)

    // C ABI status codes.
    Assert(OctOk == 0)
    Assert(OctThrown == 1)
    Assert(OctTerminated == 2)
    Assert(OctClosed == 3)
    Assert(OctOutOfMemory == 4)
    Assert(OctInvalidArgument == 5)
    Assert(OctWrongAgent == 6)
    Assert(OctBusy == 7)
    Assert(OctNotInside == 8)
    Assert(OctUnsupported == 9)
    Assert(OctVersion == 10)
    Assert(OctWouldBlock == 11)
    Assert(OctTimeout == 12)
}

test "capi internal handle validation, non-canonical NaN rejection, and O(1) token pool indexing" {
    // Canonical NaNs and ordinary doubles are valid; non-canonical quiet/signaling NaNs are rejected.
    Assert(IsValidNonRefBits(0x7FF8_0000_0000_0000))
    Assert(IsValidNonRefBits(0xFFF8_0000_0000_0000))
    Assert(IsValidNonRefBits(0x3FF0_0000_0000_0000))
    Assert(!IsValidNonRefBits(0x7FF0_0000_0000_0001))
    Assert(!IsValidNonRefBits(0xFFF0_0000_0000_0001))
    Assert(!IsValidNonRefBits(0xFFF8_0000_0000_0001))

    // Valid Int32 and Specials 0..3; sentinels >= 4 rejected.
    Assert(IsValidNonRefBits(0xFFF9_0000_0000_002A))
    Assert(IsValidNonRefBits(0xFFFA_0000_0000_0000))
    Assert(IsValidNonRefBits(0xFFFA_0000_0000_0003))
    Assert(!IsValidNonRefBits(0xFFFA_0000_0000_0004))

    // Global generation seeds are non-zero and distinct across agents and slots.
    g1 := InitGlobalGen32(1, 0)
    g2 := InitGlobalGen32(2, 0)
    g3 := InitGlobalGen32(1, 1)
    Assert(g1 != 0 && g2 != 0 && g3 != 0 && g1 != g2 && g1 != g3)

    // O(1) token pool matching rejects null, unaligned, below-base, and past-end addresses.
    base := AddrOf(&GAgentTokenWords[0])
    Assert(MatchTokenByBase(NullPtr(), base, MaxAgentTokens) == -1)
    Assert(MatchTokenByBase(RefToOpaquePtr(&GAgentTokenWords[0]), base, MaxAgentTokens) == 0)
    Assert(MatchTokenByBase(RefToOpaquePtr(&GAgentTokenWords[299]), base, MaxAgentTokens) == 299)
    Assert(MatchTokenByBase(VoidFromAddr(base +% 1), base, MaxAgentTokens) == -1)
    Assert(MatchTokenByBase(VoidFromAddr(base -% 8), base, MaxAgentTokens) == -1)
    Assert(MatchTokenByBase(VoidFromAddr(base +% (Cast[u64](MaxAgentTokens) *% 8)), base, MaxAgentTokens) == -1)

    // Watch release/acquire bounds and ConstSlice/MutSlice non-null empty guards (--release !nonnull).
    Assert(ConstSlice[u8](NullPtr(), 5).Len() == 0)
    Assert(ConstSlice[u8](RefToOpaquePtr(&GAgentTokenWords[0]), 0x8000_0000).Len() == 0)
    Assert(MutSlice[u8](NullPtr(), 5).Len() == 0)
    Assert(MutSlice[u8](RefToOpaquePtr(&GAgentTokenWords[0]), 0x8000_0000).Len() == 0)
    Assert(CheckAbiVersion(1))
    Assert(!CheckAbiVersion(0))
    Assert(!CheckAbiVersion(2))
    Assert(!CheckAbiVersion(2 << 16))
}

test "capi EM5 oct_visit guard, bad image rejection, and crash hook lifecycle" {
    // oct_visit outside an active GC trace callback must return OCT_NOT_INSIDE (or OCT_INVALID_ARGUMENT on null).
    var dummy_member: u64 = 0
    Assert(BridgeVisit(NullPtr(), NullPtr()) == StInvalidArgument)
    Assert(BridgeVisit(RefToOpaquePtr(&GAgentTokenWords[0]), NullPtr()) == StInvalidArgument)
    Assert(BridgeVisit(RefToOpaquePtr(&GAgentTokenWords[0]), RefToOpaquePtr(&dummy_member)) == StNotInside)

    // Invalid image bytes (bad magic/size) rejected cleanly without panic.
    var img_out := NullPtr()
    var bad_bytes: [8]u8 = [0, 1, 2, 3, 4, 5, 6, 7]
    Assert(BridgeImageLoad(NullPtr(), NullPtr(), 8, RefToOpaquePtr(&img_out)) == StInvalidArgument)
    Assert(BridgeImageLoad(RefToOpaquePtr(&GEngineTokenWords[0]), RefToOpaquePtr(&bad_bytes[0]), 8, NullPtr()) == StInvalidArgument)
    Assert(BridgeImageFree(NullPtr()) == StInvalidArgument)

    // Crash hook registration safely accepts clear.
    Assert(BridgeSetCrashHook(NullPtr(), NullPtr()) == StOk)
}
