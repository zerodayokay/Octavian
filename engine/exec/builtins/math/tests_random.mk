// Why: Verify determinism, cross-realm/agent independence, uniformity, non-zero fallback seeding, and known vectors for `RandomState`.
// What: Five `test` blocks covering `RandomState.Seed`, `RandomState.FromWords`, and `RandomState.Next`.
// How: Checks distribution bounds over 100,000 samples and compares against reference SipHash-1-3 and xorshift128+ bit vectors.

import oct_base.hash

test "random repeats for a fixed cluster seed, agent and realm" {
    seed := hash.Secret.New(42, 7)
    var a := RandomState.Seed(seed, 1, 0)
    var b := RandomState.Seed(seed, 1, 0)
    for _ in 0..1000 {
        Assert(a.Next().Bits() == b.Next().Bits())
    }
}

test "random: two realms, two agents, two cluster seeds give distinct sequences" {
    seed := hash.Secret.New(42, 7)
    var realm0 := RandomState.Seed(seed, 1, 0)
    var realm1 := RandomState.Seed(seed, 1, 1)
    var agent2 := RandomState.Seed(seed, 2, 0)
    var other := RandomState.Seed(hash.Secret.New(43, 7), 1, 0)
    var same := 0
    for _ in 0..64 {
        x := realm0.Next()
        if x == realm1.Next() || x == agent2.Next() || x == other.Next() {
            same += 1
        }
    }
    Assert(same == 0)
}

test "random values lie in [+0, 1) and spread over it" {
    var r := RandomState.Seed(hash.Secret.New(1, 2), 3, 4)
    var below_half := 0
    var low_tenth := 0
    for _ in 0..100000 {
        x := r.Next()
        Assert(x >= 0.0 && x < 1.0)
        Assert(x.Bits() != 0x8000_0000_0000_0000)
        if x < 0.5 {
            below_half += 1
        }
        if x < 0.1 {
            low_tenth += 1
        }
    }
    // Binomial(100000, p): five standard deviations are about 790 and 475.
    Assert(below_half > 49200 && below_half < 50800)
    Assert(low_tenth > 9500 && low_tenth < 10500)
}

test "random never starts from the all-zero state" {
    // An all-zero pair, which xorshift128+ would never leave, becomes the fixed state.
    var r := RandomState.FromWords(0, 0)
    Assert(r.s0 == ZeroSeedS0 && r.s1 == ZeroSeedS1)
    first := r.Next()
    Assert(first != r.Next())
    // Any other pair is kept, a zero word included.
    kept := RandomState.FromWords(0, 5)
    Assert(kept.s0 == 0 && kept.s1 == 5)
}

test "random: Seed is SipHash-1-3 of the agent id and realm number, Next is xorshift128+ (known answers)" {
    // From an independent Python implementation (its SipHash checked against the reference
    // SipHash-2-4 vector, then run with c = 1, d = 3; xorshift128+ with shifts 23, 17, 26), so
    // `--seed` gives the same sequence in every build.
    var r := RandomState.Seed(hash.Secret.New(42, 7), 1, 0)
    Assert(r.s0 == 0xDA3D_BC7D_1C60_6F5C && r.s1 == 0x1EFB_47D5_A86C_B4D7)
    want: [4]u64 = [0x3FB9_4401_970B_6528, 0x3FA1_60D8_51DD_EB90, 0x3FC1_8316_A503_4924, 0x3FCE_ED51_ED8F_92B8]
    for expected in want {
        Assert(r.Next().Bits() == expected)
    }
}
