// Why: shape, overflow, prototype cache, dictionary, elements, and string thresholds need one dependency-free home across oct_object.
// What: Layer and tuning constants for inline capacities, slack tracking, prototype cache size, dictionary triggers, element growth/shrink ratios, and string limits/breadcrumbs.
// How: imports nothing so every layer in oct_object can share identical compile-time constants without cycles.

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1
}

/// Maximum inline property slots per object shape.
export const MaxInlineCap: u8 = 64

/// Own properties up to which a lookup scans the descriptors; above it the shape builds an own-key table
/// before building an own-key hash table.
export const ShapeLinearLookupLimit: u16 = 8

/// Capacity of a fresh descriptor array; arrays grow to the next power of two that holds their shape's n (S13).
export const InitialDescriptorCap: u32 = 8

/// Inline capacity an allocation site starts with while slack tracking.
export const SlackInitialInlineCap: u8 = 8

/// Allocations a site observes before it settles its inline capacity.
export const SlackTrackingAllocCount: u32 = 7

/// Fewest slots an overflow store grows to.
export const OverflowMinGrowCap: u32 = 4

/// Entries in a realm's S15 prototype lookup cache, a power of two since its index is masked (S15).
export const ProtoLookupCacheCap: int = 256

/// A chain that would exceed this many properties sends its object to dictionary mode (a
/// target).
export const DictMaxChainProperties: u16 = 128

/// A shape that would get more children than this sends the adding object to dictionary mode (S18; a target).
export const DictMaxChildren: u32 = 64

/// A prototype receiving this many layout changes goes to dictionary mode (S18; a target).
export const DictPrototypeLayoutChanges: u32 = 512

/// Under the shape stress mode, every this-many-th object goes to dictionary mode at once (S16; a target).
export const StressDictionaryEvery: u32 = 4

/// The largest capacity of a lattice elements store, a power of two; a longer array goes to a Dictionary store
/// (2^28 elements).
export const ElementsMaxStoreCapacity: u32 = 0x1000_0000

/// A store that would leave more than this many holes past its capacity goes to a Dictionary store when the result
/// would be under 1 / ElementsSparseDensityDen dense (E9; a target).
export const ElementsSparseGap: u64 = 1024

/// E9's density bound for the switch to a Dictionary store: under one quarter dense (a target).
export const ElementsSparseDensityDen: u64 = 4

/// E9's way back: a Dictionary store at least 1 / ElementsUndictionaryDensityDen dense, one half, may return to a
/// lattice store (a target).
export const ElementsUndictionaryDensityDen: u64 = 2

/// E10: a length under 1 / ElementsShrinkDivisor of the store's capacity, one quarter, gets a smaller store (a target).
export const ElementsShrinkDivisor: u32 = 4

/// An elements store grows to the slots it needs plus that count shifted right by this, half again, so appends are
/// amortized O(1) (E5, E11; a target).
export const ElementsGrowthShift: u64 = 1

/// Fewest slots an elements store grows to (a target).
export const ElementsMinGrowCap: u32 = 4

/// T10: the longest string in UTF-16 units (2^30 - 25, a target), so its byte length stays below 2^32.
export const StringMaxUnits: u64 = (1 << 30) - 25

/// T11: copy short results while the payload and header fit in 64 bytes.
/// Keep the last full word as the crossover to constant-size ropes.
export const RopeMinBytes: u64 = 40

/// T11: the deepest rope (a target; 65534 leaves room for `MaxRopeDepth + 1` in `u16` and terminates `steps <= MaxRopeDepth`).
export const MaxRopeDepth: u16 = 65534

/// T11: a slice shorter than this many bytes is copied (a target).
export const SliceMinBytes: u64 = 32

/// Flat inline bytes past which external string forms take over; up to then a longer flat string is a large
/// flat-inline cell (AL6), which keeps T10's full limit (a target).
export const FlatInlineMaxBytes: u64 = 65_536

/// T13: log2 of the UTF-16 units between breadcrumbs (a target).
export const CrumbShift: u64 = 6

/// T13: UTF-16 units between breadcrumbs, a power of two by construction.
export const CrumbStride: u64 = 1 << CrumbShift
