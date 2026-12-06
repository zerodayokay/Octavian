// Why: release verifier callers need a package root witness for dependency ordering.
//
// What: Layer, which chains workspace dependency checks for verify_rel.
//
// How: sums 1 with the Layer witnesses of helios_ir and layout.

import helios_ir
import layout

/// Stub layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + helios_ir.Layer() + layout.Layer()
}
