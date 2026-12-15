// Why: Verifies x86-64 CPU feature decoding against synthetic `cpuid`/`xgetbv` bit combinations and the live host processor.
// What: `FullIds` test helper and six `test` blocks covering `v2`/`v3` gating, OS XCR0 YMM support checks, level nesting, and live `ReadIds` decoding.
// How: Exercises synthetic `Ids` values for OS/CPU combinations that cannot be toggled at runtime, then checks `Read()` against `Decode(ReadIds())`.

// The ids of a processor and OS with every bit the decode reads: a `v3` machine.
FullIds(): Ids {
    return Ids(
        max_leaf: 0x10,
        leaf1_ecx: Sse3Bit | Ssse3Bit | FmaBit | Sse41Bit | Sse42Bit | PopcntBit | OsxsaveBit | AvxBit,
        leaf7_ebx: Bmi1Bit | Avx2Bit | Bmi2Bit,
        max_ext: ExtFeatures,
        ext1_ecx: LzcntBit,
        xcr0: 0x7,
    )
}

test "cpu: every v3 bit with the OS saving YMM state decodes to v3" {
    Assert(Decode(FullIds()) == FeatureSet.V3)
}

test "cpu: v3 is refused when xgetbv shows no OS support for YMM state" {
    // AVX in the processor, OSXSAVE set, but XCR0 without bit 2 (the OS saves only x87 and SSE state).
    var ids := FullIds()
    ids.xcr0 = 0x3
    Assert(Decode(ids) == FeatureSet.V2)
    // YMM without SSE state is no valid XCR0, and is refused too.
    ids.xcr0 = 0x5
    Assert(Decode(ids) == FeatureSet.V2)
    // OSXSAVE clear: ReadIds never runs xgetbv and leaves XCR0 0.
    ids.leaf1_ecx = ids.leaf1_ecx & ~OsxsaveBit
    ids.xcr0 = 0
    Assert(Decode(ids) == FeatureSet.V2)
}

test "cpu: v3 needs each of its bits" {
    v3_ecx: [3]u32 = [FmaBit, AvxBit, OsxsaveBit]
    for bit in v3_ecx {
        var ids := FullIds()
        ids.leaf1_ecx = ids.leaf1_ecx & ~bit
        Assert(Decode(ids) == FeatureSet.V2)
    }
    v3_ebx: [3]u32 = [Bmi1Bit, Avx2Bit, Bmi2Bit]
    for bit in v3_ebx {
        var ids := FullIds()
        ids.leaf7_ebx = ids.leaf7_ebx & ~bit
        Assert(Decode(ids) == FeatureSet.V2)
    }
    var ids := FullIds()
    ids.ext1_ecx = 0
    Assert(Decode(ids) == FeatureSet.V2)
}

test "cpu: v2 needs each of its bits, and v3's bits without v2 give the baseline" {
    v2_ecx: [5]u32 = [Sse3Bit, Ssse3Bit, Sse41Bit, Sse42Bit, PopcntBit]
    for bit in v2_ecx {
        var ids := FullIds()
        ids.leaf1_ecx = ids.leaf1_ecx & ~bit
        Assert(Decode(ids) == FeatureSet.Baseline)
    }
    Assert(Decode(Ids(max_leaf: 0, leaf1_ecx: 0, leaf7_ebx: 0, max_ext: 0, ext1_ecx: 0, xcr0: 0)) == FeatureSet.Baseline)
}

test "cpu: each feature is in its level and the levels nest" {
    Assert(FeatureSet.Baseline.Has(Feature.Sse41) == false)
    Assert(FeatureSet.V2.Has(Feature.Sse41) && FeatureSet.V2.Has(Feature.Popcnt))
    v3_only: [5]Feature = [Feature.Lzcnt, Feature.Bmi1, Feature.Bmi2, Feature.Avx, Feature.Avx2]
    for f in v3_only {
        Assert(!FeatureSet.Baseline.Has(f) && !FeatureSet.V2.Has(f) && FeatureSet.V3.Has(f))
    }
    Assert(FeatureSet.V3.Has(Feature.Sse41) && FeatureSet.V3.Has(Feature.Popcnt))
}

// XCR0 bit 0, x87 state, which is always 1 (Intel SDM vol. 1 13.3).
const XcrX87: u64 = 1

test "cpu: this machine's read decodes as its ids do, and leaf 1 exists" (sys: &System) {
    ids := ReadIds()
    if Target.arch == Arch.X64 {
        Assert(ids.max_leaf >= LeafFeatures)
        // Every x86-64 processor has leaf 80000001h (its EDX holds the long-mode bit), so the extended read reached it.
        Assert(ids.max_ext >= ExtFeatures)
        // XCR0 is read only under OSXSAVE, and then holds x87 state, so an xgetbv that read nothing would fail here.
        if (ids.leaf1_ecx & OsxsaveBit) != 0 {
            Assert((ids.xcr0 & XcrX87) != 0)
        } else {
            Assert(ids.xcr0 == 0)
        }
    } else {
        Assert(ids.max_leaf == 0 && ids.max_ext == 0 && ids.xcr0 == 0)
    }
    set := Read()
    Assert(set == Decode(ids))
    sys.Print("cpu: this machine's feature set is {s}\n", (s: u8(set))) else {}
}
