// The CPU feature set (12-jit.md 3.4, J9; L4-03; L-159, L-258): one reader of `cpuid` and `xgetbv` by inline `asm`
// (L-159), written as Mk's own `Cpuid` example (doc/reference.md "Inline assembly"@cc2eefa1), and a pure decode of
// what it read into the levels the JIT compiles for. `octavian`'s root task calls `Read` once per engine and hands the
// set to compiles through each cluster's record; nothing here is a module-level variable (L-108, L-165).

import oct_base.bits

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + bits.Layer()
}

/// The feature set a cluster's compiles assume (12-jit.md 3.4): the x86-64 baseline (SSE2), `v2` (SSE3, SSSE3,
/// SSE4.1, SSE4.2, POPCNT) or `v3` (`v2` and AVX, AVX2, BMI1, BMI2, LZCNT, FMA, with the OS saving YMM state). Each
/// level holds the one below it. AVX-512 is never a level in 1.0 (L-061, L-130).
export enum FeatureSet: u8 {
    /// x86-64 with SSE2, which every x86-64 processor has.
    Baseline
    /// x86-64-v2's extensions of 12-jit.md 3.4.
    V2
    /// x86-64-v3's extensions of 12-jit.md 3.4.
    V3
}

/// An extension one of the encoder's forms needs (12-jit.md J9): the encoder asserts it against the code object's
/// feature set before it emits the form. There is no FMA feature, since the encoder has no FMA form (J9, L-130).
export enum Feature: u8 {
    /// SSE3 (`movddup`).
    Sse3
    /// SSSE3 (`pshufb`, `palignr`, `pabsb/w/d`, `pmaddubsw`, `pmulhrsw`).
    Ssse3
    /// SSE4.1 (`roundsd`, `pblendvb`, `pminsd`, `pmaxsd`, `ptest`, `pmovsx/zx`, `pextr/pinsr`; L-303 (4)).
    Sse41
    /// SSE4.2 (`pcmpgtq`).
    Sse42
    /// POPCNT.
    Popcnt
    /// LZCNT (without it `F3 0F BD` decodes as `bsr`, a different result).
    Lzcnt
    /// BMI1 (`andn`, `tzcnt`; without it `tzcnt` decodes as `bsf`).
    Bmi1
    /// BMI2 (`shlx`, `sarx`, `shrx`).
    Bmi2
    /// AVX: the VEX encoding and the 256-bit float forms.
    Avx
    /// AVX2: the 256-bit integer forms and the broadcasts from a register.
    Avx2
}

// Feature.Level is the level that first holds f: SSE3, SSSE3, SSE4.1, SSE4.2 and POPCNT are `v2`'s,
// the rest `v3`'s (12-jit.md 3.4). Every feature is listed, so a new one must be given its level.
Feature.Level(self): FeatureSet {
    return match self {
        .Sse3 | .Ssse3 | .Sse41 | .Sse42 | .Popcnt { FeatureSet.V2 }
        .Lzcnt | .Bmi1 | .Bmi2 | .Avx | .Avx2 { FeatureSet.V3 }
    }
}

/// True when the set holds f. O(1).
export FeatureSet.Has(self, f: Feature): bool {
    return u8(self) >= u8(f.Level())
}

// What one read of the processor found: the words the decode needs, each 0 when the leaf that holds it does not
// exist (Intel SDM vol. 2 CPUID; AMD64 APM vol. 3 appendix E).
struct Ids {
    // CPUID.0:EAX, the highest basic leaf.
    max_leaf: u32
    // CPUID.1:ECX.
    leaf1_ecx: u32
    // CPUID.(EAX=7, ECX=0):EBX; 0 when max_leaf < 7.
    leaf7_ebx: u32
    // CPUID.80000000h:EAX, the highest extended leaf.
    max_ext: u32
    // CPUID.80000001h:ECX; 0 when max_ext < 80000001h.
    ext1_ecx: u32
    // XCR0 as `xgetbv` with ECX = 0 reads it; 0 when CPUID.1:ECX.OSXSAVE is clear, since `xgetbv` then raises #UD.
    xcr0: u64
}

// CPUID.1:ECX bits (Intel SDM vol. 2 table 3-10).
const Sse3Bit: u32 = 1 << 0
const Ssse3Bit: u32 = 1 << 9
const FmaBit: u32 = 1 << 12
const Sse41Bit: u32 = 1 << 19
const Sse42Bit: u32 = 1 << 20
const PopcntBit: u32 = 1 << 23
const OsxsaveBit: u32 = 1 << 27
const AvxBit: u32 = 1 << 28

// CPUID.(7,0):EBX bits (Intel SDM vol. 2 table 3-8).
const Bmi1Bit: u32 = 1 << 3
const Avx2Bit: u32 = 1 << 5
const Bmi2Bit: u32 = 1 << 8

// CPUID.80000001h:ECX bit LZCNT (Intel's "LZCNT", AMD's "ABM").
const LzcntBit: u32 = 1 << 5

// XCR0 bits 1 (SSE state) and 2 (the upper halves of YMM): both set means the OS saves YMM state (Intel SDM vol. 1
// 14.3, "Detection of AVX instructions").
const XcrYmm: u64 = 0x6

// The leaves the decode reads.
const LeafFeatures: u32 = 1
const LeafExtended: u32 = 7
const ExtMax: u32 = 0x8000_0000
const ExtFeatures: u32 = 0x8000_0001

// All of bits set in word.
AllOf(word: u32, bits: u32): bool {
    return (word & bits) == bits
}

// Decode is the feature set ids show (12-jit.md 3.4). `v3` is refused unless `v2` holds, every `v3` bit is set and
// XCR0 shows the OS saving SSE and YMM state, so a processor with AVX under an OS that does not save YMM gets `v2`.
// Pure; O(1).
Decode(ids: Ids): FeatureSet {
    v2 := AllOf(ids.leaf1_ecx, Sse3Bit | Ssse3Bit | Sse41Bit | Sse42Bit | PopcntBit)
    if !v2 {
        return FeatureSet.Baseline
    }
    v3_cpu := AllOf(ids.leaf1_ecx, FmaBit | AvxBit | OsxsaveBit) && AllOf(ids.leaf7_ebx, Bmi1Bit | Avx2Bit | Bmi2Bit) && AllOf(ids.ext1_ecx, LzcntBit)
    if v3_cpu && (ids.xcr0 & XcrYmm) == XcrYmm {
        return FeatureSet.V3
    }
    return FeatureSet.V2
}

// One `cpuid` of leaf and subleaf: (eax, ebx, ecx, edx).
Cpuid(leaf: u32, sub: u32): (a: u32, b: u32, c: u32, d: u32) {
    if Target.arch != Arch.X64 {
        return (a: 0, b: 0, c: 0, d: 0)
    }
    var a := leaf
    var b: u32 = 0
    var c := sub
    var d: u32 = 0
    unsafe "invariant: cpuid writes only eax to edx and touches no memory, and rbx is restored; established by: the template keeps rbx in t around cpuid (E1104 forbids naming rbx)" {
        asm("mov {t:r}, rbx\ncpuid\nxchg {t:r}, rbx", t: out(reg) b, inout("eax") a, inout("ecx") c, out("edx") d, options(nomem, nostack, preserves_flags))
    }
    return (a: a, b: b, c: c, d: d)
}

// XCR0 by `xgetbv` with ECX = 0. Only ReadIds calls it, after it has seen CPUID.1:ECX.OSXSAVE set, which is the
// condition under which `xgetbv` does not raise #UD (Intel SDM vol. 2 XGETBV).
Xcr0(): u64 {
    if Target.arch != Arch.X64 {
        return 0
    }
    var lo: u32 = 0
    var hi: u32 = 0
    unsafe "invariant: CPUID.1:ECX.OSXSAVE is set, so xgetbv with ecx 0 reads XCR0 into edx:eax without #UD and touches nothing else; established by: ReadIds, the only caller, checks OSXSAVE first" {
        asm("xgetbv", in("ecx") u32(0), out("eax") lo, out("edx") hi, options(nomem, nostack, preserves_flags))
    }
    return (u64(hi) << 32) | u64(lo)
}

// ReadIds reads the processor's ids: `cpuid` leaves 0, 1, 7 and 80000000h, 80000001h when they exist, and XCR0 when
// the OS enabled XSAVE. At most five `cpuid`s and one `xgetbv`, but `cpuid` exits to the hypervisor in a virtual
// machine, so it stays off every hot path: `octavian`'s root task reads once per engine (L-258).
ReadIds(): Ids {
    l0 := Cpuid(0, 0)
    l1 := if l0.a >= LeafFeatures { Cpuid(LeafFeatures, 0).c } else { 0 }
    l7 := if l0.a >= LeafExtended { Cpuid(LeafExtended, 0).b } else { 0 }
    e0 := Cpuid(ExtMax, 0)
    e1 := if e0.a >= ExtFeatures { Cpuid(ExtFeatures, 0).c } else { 0 }
    xcr := if (l1 & OsxsaveBit) != 0 { Xcr0() } else { 0 }
    return Ids(max_leaf: l0.a, leaf1_ecx: l1, leaf7_ebx: l7, max_ext: e0.a, ext1_ecx: e1, xcr0: xcr)
}

/// The feature set of the processor this runs on (12-jit.md 3.4): `Decode(ReadIds())` on x86-64, Baseline elsewhere.
export Read(): FeatureSet {
    if Target.arch != Arch.X64 {
        return FeatureSet.Baseline
    }
    return Decode(ReadIds())
}
