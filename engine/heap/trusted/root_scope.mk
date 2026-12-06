// Why: moving GC pauses must inspect and relocate live 64-bit word.Value handles stored inside Env.root_scope without exposing unsafe RootScope.Visit outside trusted.
// What: VisitWordRootScope.
// How: wraps std.runtime.RootScope.Visit in a single audited unsafe block grounded by the invariant that Env.root_scope stores only 64-bit word.Value slots.

import stdrt = std.runtime

/// Visits every live 64-bit `word.Value` slot in an Octavian `std.runtime.RootScope` in insertion
/// order so a moving collector can inspect and relocate rooted handles in place.
///
/// Safety boundary: `std.runtime.RootScope.Visit` is `E1101` (`unsafe`-only) because `RootScope`
/// can hold arbitrary `T: Plain` (including raw `*T`). Octavian's `Env.root_scope` roots ONLY
/// 64-bit `word.Value` values, never raw pointers or types with bit invariants.
export VisitWordRootScope(rs: &stdrt.RootScope, const visitor: fn(mut u64)) {
    unsafe "invariant: Octavian's Env.root_scope stores only 64-bit word.Value words (never *T or types with bit invariants), and every GC visitor rewrites slots only to valid word.Value words; established by: Env.root_scope callers in oct_exec/octavian and moving-GC forwarding invariants" {
        rs.Visit(visitor)
    }
}
