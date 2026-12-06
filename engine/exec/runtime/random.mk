// Why: Math.random requires a fast, per-realm deterministic PRNG seeded from cluster,
// agent, and realm entropy without hitting OS random APIs per call.
// What: ZeroSeedS0, ZeroSeedS1, RandomState, Default, Seed, FromWords, and Next.
// How: implements xorshift128+ initialized via SplitMix64 mixing, substituting fixed
// nonzero fallback words if seeding ever produces an all-zero state.

import oct_base.bits
import oct_base.hash

// The state that replaces an all-zero seed, which xorshift128+ would never leave: the
// SplitMix64 outputs for seed 0; any fixed nonzero pair avoids the all-zero state.
/// Nonzero fallback word 0 used when a seed yields all-zero xorshift128+ state.
export const ZeroSeedS0: u64 = 0xE220_A839_7B1D_CDAF

/// Nonzero fallback word 1 used when a seed yields all-zero xorshift128+ state.
export const ZeroSeedS1: u64 = 0x6E78_9E6A_A1B9_65F4

// 2^-53: a 53-bit integer times it is a double in [0, 1), exactly.
const TwoPowMinus53: f64 = 1.1102230246251565e-16

/// RandomState is Math.random's xorshift128+ generator, two u64 words held on `runtime.Env`
/// per realm, since distinct realms must give distinct sequences.
export struct RandomState {
    export s0: u64
    export s1: u64
}

/// Default deterministic nonzero `RandomState` for isolated test environments.
export RandomState.Default(): RandomState {
    return RandomState(s0: ZeroSeedS0, s1: ZeroSeedS1)
}

/// Seed makes a realm's generator from the cluster's Math.random seed (drawn once through
/// the `entropy` hook at cluster creation, or fixed by `--seed`), the realm's agent id and
/// its realm number: each state word is SipHash-1-3 (HS1's Sip13, keyed by the cluster seed)
/// of the 8-byte agent id, the 8-byte realm number and a word tag, so realms differ in both
/// words and no realm's state reveals the seed. An all-zero result becomes a fixed nonzero
/// state. O(1); allocates nothing.
export RandomState.Seed(cluster_seed: hash.Secret, agent_id: u32, realm_number: u64): RandomState {
    var input: [17]u8 = [0; 17]
    _ = bits.WriteU64LE(mut input[0..17], 0, u64(agent_id))
    _ = bits.WriteU64LE(mut input[0..17], 8, realm_number)
    s0 := hash.Sip13Bytes64(input[0..17], cluster_seed)
    input[16] = 1
    s1 := hash.Sip13Bytes64(input[0..17], cluster_seed)
    return RandomState.FromWords(s0, s1)
}

/// FromWords is the generator with state words s0 and s1, an all-zero pair replaced by the
/// fixed nonzero one, since xorshift128+ never leaves the zero state.
export RandomState.FromWords(s0: u64, s1: u64): RandomState {
    if s0 == 0 && s1 == 0 {
        return RandomState(s0: ZeroSeedS0, s1: ZeroSeedS1)
    }
    return RandomState(s0: s0, s1: s1)
}

/// Next is Math.random's value: the next xorshift128+ output's top 53 bits as a double in
/// [+0, 1), approximately uniform. O(1); allocates nothing.
// ECMA-262 21.3.2.28 Math.random (sec-math.random)
export RandomState.Next(mut self): f64 {
    // xorshift128+ with the shifts 23, 17 and 26 of Vigna's first version (V8's too); the
    // sum's low bits are its weakest, so the double takes the top 53.
    var x := self.s0
    y := self.s1
    self.s0 = y
    x = x ^ (x << 23)
    x = x ^ (x >> 17) ^ y ^ (y >> 26)
    self.s1 = x
    return Cast[f64]((x +% y) >> 11) * TwoPowMinus53
}
