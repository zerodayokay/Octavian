// The native cursor step and the protocol fallback must see the same
// state layout, including after a moving collection.

import oct_object.cell

/// Tagged discriminator values and offsets for an ordered iterator.
export CursorLayout(): (
    keys: i32, values: i32, slots: i32, collection: i32, hint: i32, generation: i32, capacity: i32, last_seq: i32, limit: i32,
) {
    return (
        keys: Trunc[i32](TagIterator | (IterKindKeys << 8)),
        values: Trunc[i32](TagIterator | (IterKindValues << 8)),
        slots: Trunc[i32](IterStateSlots),
        collection: Trunc[i32](cell.OverflowSlotOffset(ISlotCol)),
        hint: Trunc[i32](cell.OverflowSlotOffset(ISlotHint)),
        generation: Trunc[i32](cell.OverflowSlotOffset(ISlotGen)),
        capacity: Trunc[i32](cell.OverflowSlotOffset(ISlotGen) + 4),
        last_seq: Trunc[i32](cell.OverflowSlotOffset(ISlotLastSeq)),
        limit: Trunc[i32](MaxTableEntries),
    )
}
