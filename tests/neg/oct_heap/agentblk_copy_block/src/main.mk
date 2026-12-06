import oct_heap.trusted

/// The block is linear: a copy moves it, and the original cannot be split or freed again (copy_block; L-352; E0401).
export CopyBlock(b: trusted.AgentBlock): u32 {
    var b1 := b
    b2 := b1
    _ = b1.Split()
    return b2.Free()
}
