// The native step and the protocol fallback share the cursor layout.

/// Offsets and bounds for an ordered iterator in the native tier.
export CursorLayout(): (
    values: i32, kind: i32, collection: i32, hint: i32, generation: i32, capacity: i32, last_seq: i32, limit: i32,
) {
    return (
        values: Trunc[i32](IterKindValues),
        kind: Trunc[i32](OffCursorKind),
        collection: Trunc[i32](OffCursorOwner),
        hint: Trunc[i32](OffCursorHint),
        generation: Trunc[i32](OffCursorGen),
        capacity: Trunc[i32](OffCursorCap),
        last_seq: Trunc[i32](OffCursorSeq),
        limit: Trunc[i32](MaxTableEntries),
    )
}
