// Why: Provides a deterministic, splittable SplitMix64 pseudorandom number generator for `jsgen`.
// What: `Rng`, `ForProgram`, `Rng.Next`, `Rng.Below`, `Rng.Chance`, and `Rng.Pick`.
// How: Mixes `(seed, index)` independently per program using SplitMix64 (Steele, Lea, and Flood, OOPSLA 2014) so program `i` depends solely on `(seed, i)`.

/// A SplitMix64 stream.
export struct Rng {
    state: u64
}

/// ForProgram is the stream of program `index` of `seed`: each program has
/// a stream of its own, so program i is the same whatever was made before.
export ForProgram(seed: u64, index: int): Rng {
    var r := Rng(state: seed)
    r.state = r.Next() ^ (Cast[u64](index) *% 0xD1B54A32D192ED03)
    return r
}

/// Next is the stream's next 64 bits.
export Rng.Next(mut self): u64 {
    self.state = self.state +% 0x9E3779B97F4A7C15
    var z := self.state
    z = (z ^ (z >> 30)) *% 0xBF58476D1CE4E5B9
    z = (z ^ (z >> 27)) *% 0x94D049BB133111EB
    return z ^ (z >> 31)
}

/// Below is a number in 0..n; n must be positive. The modulo's bias, under
/// 2^-50 for the n used here, does not matter to a test generator.
export Rng.Below(mut self, n: int): int {
    return Cast[int](self.Next() % Cast[u64](n))
}

/// Chance is true with probability percent / 100.
export Rng.Chance(mut self, percent: int): bool {
    return self.Below(100) < percent
}

/// Pick returns an index into weights, each index with probability
/// proportional to its weight; the weights must not all be 0.
export Rng.Pick(mut self, weights: []int): int {
    var total := 0
    for w in weights {
        total += w
    }
    var r := self.Below(total)
    for i, w in weights {
        if r < w {
            return i
        }
        r -= w
    }
    return weights.Len() - 1
}
