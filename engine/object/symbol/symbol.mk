// Why: JavaScript symbols, global Symbol.for registry entries, well-known symbols, and WeakMap eligibility need pinned 24-byte cells and lock-free interning.
// What: FormSymbol, SymbolCellBytes, FlagRegistered, FlagWellKnown, accessors (SymbolFlags, IdentityHash, KeyHash, Description, IsSymbol), NewSymbol, CanBeHeldWeakly, SymbolRegistry, SymbolFor, KeyForSymbol, WellKnownId, WellKnownSymbols, SY1Failed, SY4Failed, PrepareSymbolForPublish, CheckSymbolCell, and Layer.
// How: stores flags in aux8, identity and key hashes in word 1, and description in word 2; SymbolRegistry uses a cluster-wide ConcurrentTable keyed by atom index and key hash.

import cell
import oct_base.hash
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import string

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + string.Layer()
}

// Symbols: 24-byte cells, allocated old and pinned; the well-known symbols and the registered
// ones live in cluster-owned public pinned blocks.

/// A symbol cell's shape id: its internal instance type.
export const FormSymbol: u32 = u32(cell.InstanceInternalSymbol)

/// A symbol cell's size (SY1): word 0, word 1 (identity hash | key hash), word 2 (description).
export const SymbolCellBytes: u64 = 24

/// `aux8` flag: the symbol is in the registry (`Symbol.for`, SY2).
export const FlagRegistered: u8 = 1 << 0
/// `aux8` flag: the symbol is well-known (SY2).
export const FlagWellKnown: u8 = 1 << 1

/// Word 1 low: the identity hash (HS3).
const OffIdHash: u64 = 8
/// Word 1 high: the identity hash through HS2's keyed mix under the cluster's secret, the hash a property key naming
/// the symbol carries (PR1), computed once at creation so a key conversion runs no mix (review R13).
const OffKeyHash: u64 = 12
/// Word 2: the description, a string value or `undefined`.
const OffDescription: u64 = 16

/// A symbol's flags, read through the cage's checked byte read (matching `string.Cells.Flags`).
export SymbolFlags(cl: string.Cells, sym: u32): u8 {
    return cl.c.ReadObjectByte((u64(sym) << 3) +% cage.OffAux8)
}

/// A symbol's identity hash (HS3): never 0 in its low 16 bits.
export IdentityHash(cl: string.Cells, sym: u32): u32 {
    return cl.bt.CellLoadRef32(cl.c, sym, SymbolCellBytes, OffIdHash)
}

/// A symbol's property-key hash: its identity hash mixed by HS2 under the cluster's secret, cached at creation.
export KeyHash(cl: string.Cells, sym: u32): u32 {
    return cl.bt.CellLoadRef32(cl.c, sym, SymbolCellBytes, OffKeyHash)
}

/// A symbol's [[Description]]: a string value or `undefined`.
export Description(cl: string.Cells, sym: u32): word.Value {
    return cl.bt.CellLoadValue(cl.c, sym, SymbolCellBytes, OffDescription)
}

/// True for a symbol cell.
export IsSymbol(cl: string.Cells, idx: u32): bool {
    return cl.Form(idx) == FormSymbol
}

/// Writes a fresh symbol's words 1 and 2: the identity hash and its key hash (HS2), and the description. The cell is
/// old, so the description's initializing store runs BR4's old-space form: no SATB read, but the generational test,
/// since the description may be a nursery string.
InitSymbol(h: mut string.StrHeap, sym: u32, id_hash: u32, description: word.Value) {
    _ = h.bt.CellStoreRef32(h.c, sym, SymbolCellBytes, OffIdHash, id_hash)
    _ = h.bt.CellStoreRef32(h.c, sym, SymbolCellBytes, OffKeyHash, hash.MixU32(id_hash, h.secret))
    _ = barrier.InitOldValueBarrier(h.c, mut *h.bt, mut *h.bctx, mut *h.agent_cx, sym, SymbolCellBytes, OffDescription, description)
}

/// A new private symbol (ECMA-262 20.4.1.1 Symbol ( [ description ] ), esid sec-symbol-description, step 4: a new
/// Symbol whose [[Description]] is descString; steps 1 to 3, the NewTarget check and ToString, are the builtin's,
/// built-in `Symbol`): old and pinned, its identity hash drawn from the agent's generator (HS3).
export NewSymbol(
    h: mut string.StrHeap,
    pinned: mut halo.PinnedSymbolAllocator,
    hasher: &cell.AgentHashGen,
    description: word.Value,
): OutOfMemory!u32 {
    sym := pinned.AllocPinned(h.c, h.tbl, h.pool, mut *h.bt, mut *h.chunks, mut h.old.pinned_credit, &*h.agent_cx, SymbolCellBytes, FormSymbol, 0, none) else {
        fail OutOfMemory
    }
    InitSymbol(mut *h, sym, hasher.Next(), description)
    return sym
}

/// A new public pinned symbol (SY2: well-known and registered symbols), whose description is an atom, itself public
/// (T14), so no public cell names a private one (H3).
PublicSymbol(h: mut string.StrHeap, hasher: &cell.AgentHashGen, description_atom: u32, flags: u8): OutOfMemory!u32 {
    sym := try h.AllocPublicPinned(SymbolCellBytes, FormSymbol, flags)
    InitSymbol(mut *h, sym, hasher.Next(), word.EncodeStringUnchecked(description_atom))
    return sym
}

/// CanBeHeldWeakly (ECMA-262 9.13, esid sec-canbeheldweakly; SY3).
export CanBeHeldWeakly(cl: string.Cells, v: word.Value): bool {
    // 1. If v is an Object, return true.
    if word.IsObject(v) {
        return true
    }
    // 2. If v is a Symbol and KeyForSymbol(v) is undefined, return true: only a registered symbol has a key.
    if word.IsSymbol(v) {
        return (SymbolFlags(cl, word.RefIndex(v)) & FlagRegistered) == 0
    }
    // 3. Return false.
    return false
}

/// The cluster-wide registry of `Symbol.for` (SY2): from an atom to its registered symbol, a concurrent table whose
/// readers take no lock. OCT: ECMA-262 9.6 keeps [[GlobalSymbolRegistry]] per agent; one registry per cluster
/// is visible only when agents share a cluster.
export linear struct SymbolRegistry {
    table: trusted.ConcurrentTable[u32, u32]
}

/// The registry's hash of an atom key when none is supplied; lookups pass the atom's own keyed hash (HS1).
AtomIndexHash(k: u32): u64 {
    return u64(k) *% 0x9E37_79B9_7F4A_7C15
}

/// Atom-key equality: atoms are unique per string (T14), so equal keys are equal indexes.
AtomIndexEq(a: u32, b: u32): bool {
    return a == b
}

/// Makes an empty registry in `pool`'s trusted space.
export SymbolRegistry.New(pool: &trusted.TrustedPool): vm.Error!SymbolRegistry {
    return SymbolRegistry(table: try trusted.ConcurrentTable[u32, u32].New(pool, 64, AtomIndexHash, AtomIndexEq))
}

/// Releases the registry (the symbols stay, pinned).
export SymbolRegistry.Release(self, pool: &trusted.TrustedPool) {
    SymbolRegistry(table) := self
    table.Release(pool)
}

/// The symbol registered under atom `key`, whose table hash is `key_hash`, or none.
export SymbolRegistry.Find(&self, key: u32, key_hash: u32): ?u32 {
    return self.table.GetWithHash(key, u64(key_hash))
}

/// Registers `candidate` under atom `key` unless another task registered one first, and returns the registered one.
export SymbolRegistry.Publish(&self, pool: &trusted.TrustedPool, key: u32, key_hash: u32, candidate: u32): vm.Error!u32 {
    res := try self.table.InsertIfAbsentWithHash(pool, key, candidate, u64(key_hash))
    return res.value
}

/// Symbol.for ( key ) (ECMA-262 20.4.2.2, esid sec-symbol.for) after step 1's ToString:
/// `key` is a string cell.
export SymbolFor(
    h: mut string.StrHeap,
    atoms: &string.AtomTable,
    registry: &SymbolRegistry,
    hasher: &cell.AgentHashGen,
    key: u32,
): string.StrError!u32 {
    atom := try h.Intern(atoms, key)
    key_hash := HashOfAtom(h.Cells(), atom, h.secret)
    // 2. For each element e of the GlobalSymbolRegistry List, if e.[[Key]] is stringKey, return e.[[Symbol]].
    if found := registry.Find(atom, key_hash) {
        return found
    }
    // 3. Assert: the GlobalSymbolRegistry List does not contain an entry for stringKey.
    // 4. Let newSymbol be a new Symbol whose [[Description]] is stringKey.
    sym := try PublicSymbol(mut *h, hasher, atom, FlagRegistered)
    // 5. Append the GlobalSymbolRegistry Record { [[Key]]: stringKey, [[Symbol]]: newSymbol } to the List; a task
    //    that registered the key first wins, and this symbol stays unreachable.
    // 6. Return newSymbol.
    return registry.Publish(h.pool, atom, key_hash, sym) else {
        fail OutOfMemory
    }
}

/// An atom's table hash: its cached hash, or its array index through HS2's mix (HS1).
HashOfAtom(cl: string.Cells, atom: u32, secret: hash.Secret): u32 {
    return cl.CachedInfo(atom, cl.Flags(atom)).Key(secret)
}

/// KeyForSymbol ( sym ) (ECMA-262 20.4.5.1, esid sec-keyforsymbol): the registered key, else `undefined`.
export KeyForSymbol(cl: string.Cells, sym: u32): word.Value {
    // 1. For each element e of the GlobalSymbolRegistry List, if SameValue(e.[[Symbol]], sym) is true, return
    //    e.[[Key]]: a registered symbol's description is its key.
    if (SymbolFlags(cl, sym) & FlagRegistered) != 0 {
        return Description(cl, sym)
    }
    // 2. Assert: the GlobalSymbolRegistry List does not contain an entry for sym. 3. Return undefined.
    return word.Undefined
}

/// The well-known symbols (ECMA-262 6.1.5.1, Table 1), in the table's order.
export enum WellKnownId: u8 {
    AsyncIterator
    HasInstance
    IsConcatSpreadable
    Iterator
    Match
    MatchAll
    Replace
    Search
    Species
    Split
    ToPrimitive
    ToStringTag
    Unscopables
    Dispose
    AsyncDispose
}

/// The number of well-known symbols.
export const WellKnownCount: int = 15

/// Each well-known symbol's [[Description]] (Table 1's "Description" column).
const WellKnownNames: [WellKnownCount]str = [
    "Symbol.asyncIterator",
    "Symbol.hasInstance",
    "Symbol.isConcatSpreadable",
    "Symbol.iterator",
    "Symbol.match",
    "Symbol.matchAll",
    "Symbol.replace",
    "Symbol.search",
    "Symbol.species",
    "Symbol.split",
    "Symbol.toPrimitive",
    "Symbol.toStringTag",
    "Symbol.unscopables",
    "Symbol.dispose",
    "Symbol.asyncDispose",
]

/// The cluster's well-known symbols (SY2): created once per cluster, public and pinned, shared by every realm.
export struct WellKnownSymbols {
    syms: [WellKnownCount]u32
}

/// Creates the well-known symbols, each described by its atom.
export NewWellKnownSymbols(h: mut string.StrHeap, atoms: &string.AtomTable, hasher: &cell.AgentHashGen): string.StrError!WellKnownSymbols {
    var w := WellKnownSymbols(syms: [0; WellKnownCount])
    for i in 0..WellKnownCount {
        atom := try h.InternBytes(atoms, WellKnownNames[i].AsBytes())
        w.syms[i] = try PublicSymbol(mut *h, hasher, atom, FlagWellKnown)
    }
    return w
}

/// The well-known symbol `id`.
export WellKnownSymbols.Get(&self, id: WellKnownId): u32 {
    return self.syms[Cast[int](u32(id))]
}

/// The invariant code for a cell that breaks SY1 (symbol must stay pinned, valid description).
export const SY1Failed: u32 = cx.InvariantCode(0x53, 1)
/// The invariant code for a cell that breaks SY4 (public symbol's description must be public and prepared per T15).
export const SY4Failed: u32 = cx.InvariantCode(0x53, 4)

/// Prepares a symbol for publication by preparing its
/// `[[Description]]` string (flattening any rope, unthinning, hashing, canonical-numeric, breadcrumbs) and
/// updating `OffDescription` while the symbol is still private when flattening replaced a rope/thin cell.
export PrepareSymbolForPublish(h: mut string.StrHeap, sym: u32): string.StrError!void {
    desc := Description(h.Cells(), sym)
    if !word.IsString(desc) {
        return
    }
    raw_s := word.RefIndex(desc)
    prep := try h.PrepareForPublish(raw_s)
    if prep != raw_s && (h.Cells().Gc(sym) & cage.GcPublic) == 0 {
        _ = barrier.WriteBarrierValue(h.c, mut *h.bt, mut *h.bctx, mut *h.agent_cx, sym, SymbolCellBytes, OffDescription, word.EncodeStringUnchecked(prep))
    }
}

/// HV1 check on a symbol cell `idx` (SY1 and SY4): verifies `GcPinned`, valid description (`undefined` or string),
/// and for public symbols that any string description is also public and passes `T15` (`CheckPublishedString`).
export CheckSymbolCell(cl: string.Cells, idx: u32, secret: ?hash.Secret): u32 {
    if cl.Form(idx) != FormSymbol {
        return cx.CheckPassed
    }
    gc := cl.Gc(idx)
    if (gc & cage.GcPinned) == 0 {
        return SY1Failed
    }
    desc := Description(cl, idx)
    if desc == word.Undefined {
        return cx.CheckPassed
    }
    if !word.IsString(desc) {
        return SY1Failed
    }
    d := word.RefIndex(desc)
    if (gc & cage.GcPublic) != 0 {
        if (cl.Gc(d) & cage.GcPublic) == 0 {
            return SY4Failed
        }
        if string.CheckPublishedString(cl, d, secret) != cx.CheckPassed {
            return SY4Failed
        }
    } else {
        if string.CheckString(cl, d, secret) != cx.CheckPassed {
            return SY1Failed
        }
    }
    return cx.CheckPassed
}
