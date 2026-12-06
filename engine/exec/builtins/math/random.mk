// Why: Re-export `runtime.RandomState` and its fallback seed constants within `builtins.math` so callers and tests share one PRNG state type.
// What: `RandomState` (and private `ZeroSeedS0`, `ZeroSeedS1`).
// How: Aliases `runtime.RandomState` owned by `runtime.Env` without duplicating state or seed logic.

import runtime

const ZeroSeedS0: u64 = runtime.ZeroSeedS0
const ZeroSeedS1: u64 = runtime.ZeroSeedS1

/// Re-exported `Math.random` xorshift128+ generator state.
export type RandomState = runtime.RandomState
