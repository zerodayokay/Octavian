# Differential Test Corpus (`diff-tests`)

Deterministic JavaScript and TypeScript programs compared across Octavian configurations (`ray`, `quicken`, `glint-first`, `helios-o1-forced`, `helios-o2-forced`, `exits`, `default`) against `ray-fallback` (`--tiers=ray --fallback-only`) in `T1`/`T2`, and cross-checked against pinned external peer shells (`qjs`, `d8`, `jsc`, `js`) in `T3` (`design/17-testing.md` sections 4–5, `L-323`).

Every reduced differential or fuzzer mismatch lands here via `oct_reduce` (`VT8`).
