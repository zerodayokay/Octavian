// Why: workspace layer verification requires a root module witness for helios_ir.
// What: Layer(), anchoring helios_ir directly above layout.
// How: imports layout and returns 1 + layout.Layer() with no additional dependencies.

import layout

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + layout.Layer()
}
