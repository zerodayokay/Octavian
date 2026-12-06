// Why: ECMA-262 PrivateNames need unique, non-JS-visible keys that share the Symbol cell layout for uniform descriptor and GC handling.
// What: FlagPrivateName, IsPrivateName, and NewPrivateName.
// How: allocates a pinned 24-byte InstanceInternalSymbol cell flagged with FlagPrivateName, storing a fresh identity hash, keyed hash, and description atom.

import cell
import oct_heap.halo
import oct_heap.word
import string

// Private names: the keys of private fields, methods and accessors, and of a class's brand. A private
// name is never a JavaScript value: it appears only as a descriptor key (S13) and as an operand constant of the
// private-access bytecodes. Each evaluation of a class body makes its names afresh.
//
// The cell is SY1's 24-byte layout and form, with `FlagPrivateName` in `aux8`: word 0, word 1 the identity hash (HS3)
// and its key hash (HS2), word 2 the description, the identifier's atom as a String value. PN1 lists the same three
// fields. Sharing the form keeps the key machinery unchanged: a descriptor key that is a private name reads as a
// symbol-form key (`prop.CellKeys`), private because its cell is not public (S12), with its hash at word 1's high
// half, so own-key tables (S14) and dictionary mode (S18) treat it as any symbol key, and the cell type table keeps
// one instance-type row.
// OCT: PN1 names the fields in the order (word 0, description, hash); SY1's order is kept so one row traces both.

/// `aux8` flag: the cell is a private name (PN1), not a symbol.
export const FlagPrivateName: u8 = 1 << 2

/// True when cell `idx` is a private name.
export IsPrivateName(cl: string.Cells, idx: u32): bool {
    return IsSymbol(cl, idx) && (SymbolFlags(cl, idx) & FlagPrivateName) != 0
}

/// A new private name described by atom `description` (the identifier, `#x`): old and pinned (PN1, AL4), so its cage
/// index never changes while a shape names it (S12, S13), private to the agent, its identity hash drawn from the
/// agent's generator (HS3). ClassDefinitionEvaluation (ECMA-262 15.7.14, esid sec-runtime-semantics-classdefinitionevaluation)
/// step 6.a's "a new Private Name whose [[Description]] is description" calls this once per private identifier per
/// evaluation (a getter and setter pair shares one).
export NewPrivateName(
    h: mut string.StrHeap,
    pinned: mut halo.PinnedSymbolAllocator,
    hasher: &cell.AgentHashGen,
    description: u32,
): OutOfMemory!u32 {
    name := pinned.AllocPinned(h.c, h.tbl, h.pool, mut *h.bt, mut *h.chunks, mut h.old.pinned_credit, &*h.agent_cx, SymbolCellBytes, FormSymbol, FlagPrivateName, none) else {
        fail OutOfMemory
    }
    InitSymbol(mut *h, name, hasher.Next(), word.EncodeStringUnchecked(description))
    return name
}
