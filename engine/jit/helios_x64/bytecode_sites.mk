// Why: A lazy frame state names the next instruction. Calls and
// deoptimization must still agree on the actual side-effecting site.
// What: Bytecode positions and optional global or module data per site.
// How: The decoder records instructions in ascending PC order. Locate
// the shared boundary once and prefer a matching end over a start.

/// One instruction in the ordered function-local site table. The
/// slot and the fold information are only meaningful for eligible
/// global assignments and module binding reads.
export struct BytecodeSite {
    export op_code: u32
    export ins_pc: u32
    export next_pc: u32
    export slot: u32
    export key_atom: u32
    export realm_addr: u64
    // an `LdModuleVar` of an initialized module-owned `const` binding holding a non-reference primitive
    // reads `fold` (that value word) as a constant instead of calling `HeliosClusterLdModuleVar`.
    export has_fold: bool
    export fold: u64
}

const NoBytecodeSites: [0]BytecodeSite = []

const AnySiteOp: u32 = 0xFFFF_FFFF
const NoBindingSlot: u32 = 0xFFFF_FFFF

// The generic shim uses the top bit to distinguish an exact PC from
// a lazy offset it must resolve from the verified image.
const ExactInstructionPc: u32 = 1 << 31

SiteAt(sites: []BytecodeSite, op: u32, offset: u32): ?BytecodeSite {
    var lo := 0
    var hi := sites.Len()
    for lo < hi {
        mid := lo + (hi - lo) / 2
        if sites[mid].next_pc < offset {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    for lo < sites.Len() && sites[lo].ins_pc <= offset {
        s := sites[lo]
        if (s.next_pc == offset || s.ins_pc == offset) && (op == AnySiteOp || s.op_code == op) {
            return some(s)
        }
        lo += 1
    }
    return none
}

SlottedSite(site: ?BytecodeSite): ?BytecodeSite {
    s := site else { return none }
    return if s.slot == NoBindingSlot { none } else { site }
}

DirectPc(site: ?BytecodeSite, offset: u32): u32 {
    s := site else { return offset }
    return s.ins_pc | ExactInstructionPc
}
