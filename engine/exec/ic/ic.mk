// Why: inline-cache side tables store immutable per-kind stub records decoupled from both Ray and Glint tiers.
// What: Layer, the workspace dependency witness connecting oct_exec.ic to oct_heap.trusted.
// How: per-kind tables of 64-byte stub records chain from a site's atomic head word via compare-and-swap while ic/attach constructs records.

import oct_heap.trusted

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + trusted.Layer()
}
