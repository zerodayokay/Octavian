// Why: ECMA-262 property keys must be split once into array indices, interned atoms, symbols, or private names with cached hashes.
// What: PropertyKey, ArrayIndexOfNumber, AtomPropertyKey, SymbolPropertyKey, StringPropertyKey, NumberPropertyKey, ToPropertyKey, KeyNoAlloc, and CellKeys.
// How: normalizes array-index strings and numbers into u32 indices, interns string names via AtomTable, uses an agent-local 256-entry number-key cache, and packs private-name flags into PropKey.

import oct_base.hash
import oct_base.num
import oct_heap.cage
import oct_heap.word
import string
import symbol

// PR1: a property key inside the engine is an array index (a number in [0, 2^32 - 2], never a string), an atom (T14),
// a symbol or a private name. Conversion splits indexed from named once, so a keyed access
// goes to the elements or to the shape with no second test.

/// A property key after PR1's split: an array index, which the elements hold (section 4), or a named key, which the
/// shape or the property dictionary holds (S13, S18).
export enum PropertyKey {
    Index(i: u32)
    Named(k: PropKey)
}

/// The array index a Number names (PR1), if it is one: an integral value in [0, 2^32 - 2]. -0 is index 0, since
/// ToString(-0) is "0" (ECMA-262 6.1.6.1.20 step 2).
export ArrayIndexOfNumber(x: f64): ?u32 {
    // The range test is false for NaN, so the Cast below never sees NaN, an infinity or a value past u32 (Mk's Cast
    // panics on those: doc/reference.md:1094@0f3dfb63).
    if !(x >= 0.0 && x <= 4294967294.0) {
        return none
    }
    i := Cast[u32](x)
    if f64(i) != x {
        return none
    }
    return some(i)
}

/// The named key of atom `atom` whose HS1 hash is `hash`: an atom is public (T14), never a private cell.
AtomName(atom: u32, hash: u32): PropKey {
    return PropKey(word: word.EncodeStringUnchecked(atom), hash: hash, private_cell: false)
}

/// The named key of atom `atom` (T14), or its index when it is an array-index atom (flag bit 4, HS1): an atom's flags
/// and hash were computed when it was interned, so this reads two fields and hashes nothing.
export AtomPropertyKey(cl: string.Cells, atom: u32): PropertyKey {
    return AtomKey(cl, atom, cl.Flags(atom))
}

/// AtomPropertyKey for a caller that has read the atom's `flags`: word 1 is the index or the hash (HS1).
AtomKey(cl: string.Cells, atom: u32, flags: u8): PropertyKey {
    if (flags & string.FlagArrayIndex) != 0 {
        return PropertyKey.Index(i: cl.HashField(atom))
    }
    return PropertyKey.Named(k: AtomName(atom, cl.HashField(atom)))
}

/// The key of symbol `sym` (SY1): its identity hash through HS2's keyed mix, cached in the cell at creation, and
/// whether it is a private cell, which makes a shape naming it agent-local (S12). Well-known and registered symbols
/// are public (SY2); `Symbol()`'s are not. Two cell reads, no hashing.
export SymbolPropertyKey(cl: string.Cells, sym: u32): PropKey {
    gc := cl.bt.CellLoadGc(cl.c, sym, symbol.SymbolCellBytes)
    return PropKey(word: word.EncodeSymbolUnchecked(sym), hash: symbol.KeyHash(cl, sym), private_cell: (gc & cage.GcPublic) == 0)
}

/// The key of string `s` (PR1): an array-index string (flag bit 4) gives its index without interning, any other its
/// atom (T14), interned on the first use of a string that is not one yet. A string interned before forwards to its
/// atom (T14's thin form), so converting it again is one hop and no interning.
export StringPropertyKey(h: mut string.StrHeap, atoms: &string.AtomTable, s: u32): string.StrError!PropertyKey {
    cl := h.Cells()
    r := cl.Unthin(s)
    flags := cl.Flags(r)
    if (flags & string.FlagAtom) != 0 {
        return AtomKey(cl, r, flags)
    }
    // Word 1 tells an index from a name (HS1). A string not hashed yet is hashed first, flattening a rope (T12) and
    // caching the result, so an index string never becomes a permanent atom (T14) just to be split.
    info := if (flags & string.FlagHash) != 0 { cl.CachedInfo(r, flags) } else { try h.HashOf(s) }
    if info.index {
        return PropertyKey.Index(i: info.field)
    }
    // Interning the original lets a flattened rope forward straight to the atom, whose hash is these bytes' (HS1).
    atom := try h.Intern(atoms, s)
    return PropertyKey.Named(k: AtomName(atom, info.field))
}

/// The number-key cache's entry of a named key: the atom's cage index in the low half and its hash in the high half,
/// so a hit rebuilds the key with no cell read.
PackNumKey(k: &PropKey): u64 {
    return u64(word.RefIndex(k.word)) | (u64(k.hash) << 32)
}

/// The named key an entry of the number-key cache packs (PackNumKey).
UnpackNumKey(e: u64): PropKey {
    return AtomName(Trunc[u32](e), Trunc[u32](e >> 32))
}

/// The slot of the number-key cache that canonical double bits `bits` map to: the top 8 bits of a multiplicative mix
/// (Fibonacci hashing), which every bit of the double reaches, so integral values, whose low mantissa bits are zero,
/// still spread. Direct-mapped: a slot holds one entry, and a miss replaces it. The shift keeps `NumKeyCacheEntries`
/// (256) slots.
NumKeySlot(bits: u64): u32 {
    return Trunc[u32]((bits *% 0x9E37_79B9_7F4A_7C15) >> NumKeySlotShift)
}

/// 64 minus log2 of `halo.NumKeyCacheEntries` (256).
const NumKeySlotShift: u64 = 56

/// The key of Number `x` (PR1): its index when it is an array index, else the atom of ToString(x), found first in the
/// agent's 256-entry number-key cache, keyed by the double's canonical bits (one NaN). A hit is a mix, two
/// word loads and a compare, with no allocation; a miss formats and interns the number and replaces the slot's entry.
/// An empty entry is (0, 0) (the record is zero-filled when made, `trusted.AgentTrustedAlloc.AllocRecord`), and bits 0
/// (+0) are an index, never looked up, so an empty entry never hits.
/// OCT: the cached atoms are not traced; the public collector that sweeps unused atoms
/// must clear every agent's cache (`halo.AgentObjectState.ClearNumKeyCache`) when it does.
export NumberPropertyKey(h: mut string.StrHeap, atoms: &string.AtomTable, x: f64): string.StrError!PropertyKey {
    if i := ArrayIndexOfNumber(x) {
        return PropertyKey.Index(i: i)
    }
    bits := word.Box(x)
    slot := NumKeySlot(bits)
    e := h.state.GetNumKeyCache(slot)
    if e.num_bits == bits {
        return PropertyKey.Named(k: UnpackNumKey(e.str_word))
    }
    k := try InternNumber(mut *h, atoms, x)
    _ = h.state.SetNumKeyCache(slot, word.Box(x), PackNumKey(&k))
    return PropertyKey.Named(k: k)
}

/// The atom of ToString(x) for a Number that is not an array index, so never an array-index atom: the cache's miss path.
/// Formats into a 32-byte stack buffer (`num.NumberStringCap`), no allocation but the atom's.
InternNumber(h: mut string.StrHeap, atoms: &string.AtomTable, x: f64): string.StrError!PropKey {
    var buf: [num.NumberStringCap]u8 = [0; num.NumberStringCap]
    n := num.NumberToStringInto(mut buf, x)
    atom := try h.InternBytes(atoms, buf[0..n])
    return AtomName(atom, h.Cells().HashField(atom))
}

/// The atom of a primitive's name, for ToString of `undefined`, `null`, `true` and `false` (ECMA-262 7.1.17, Table 12).
NamedAtomKey(h: mut string.StrHeap, atoms: &string.AtomTable, name: str): string.StrError!PropertyKey {
    atom := try h.InternBytes(atoms, name.AsBytes())
    return AtomPropertyKey(h.Cells(), atom)
}

// ECMA-262 7.1.19 ToPropertyKey ( argument ) (sec-topropertykey)
/// ToPropertyKey of a primitive `v`, split as PR1 splits keys; none for an Object or a BigInt, whose conversion is the
/// caller's (ToPrimitive, BigInt::toString), after which it calls this with the primitive or the string.
export ToPropertyKey(h: mut string.StrHeap, atoms: &string.AtomTable, v: word.Value): string.StrError!?PropertyKey {
    // 1. Let key be ? ToPrimitive(argument, string).
    // OCT: an Object needs ToPrimitive, which calls script; the runtime's caller does it first.
    if word.IsInt32(v) {
        // 3. Return ! ToString(key), split by PR1: a non-negative int32 is an array index.
        n := word.UnboxInt32(v)
        if n >= 0 {
            return some(PropertyKey.Index(i: Cast[u32](n)))
        }
        return some(try NumberPropertyKey(mut *h, atoms, f64(n)))
    }
    if word.IsDouble(v) {
        // 3. Return ! ToString(key) (PR1: the index, or the atom through the number-key cache).
        return some(try NumberPropertyKey(mut *h, atoms, word.UnboxDouble(v)))
    }
    if word.IsString(v) {
        // 3. Return ! ToString(key): the string itself, as its index or its atom.
        return some(try StringPropertyKey(mut *h, atoms, word.RefIndex(v)))
    }
    if word.IsSymbol(v) {
        // 2. If key is a Symbol, return key.
        return some(PropertyKey.Named(k: SymbolPropertyKey(h.Cells(), word.RefIndex(v))))
    }
    // 3. Return ! ToString(key), for the other primitives (Table 12).
    if word.IsUndefined(v) {
        return some(try NamedAtomKey(mut *h, atoms, "undefined"))
    }
    if word.IsNull(v) {
        return some(try NamedAtomKey(mut *h, atoms, "null"))
    }
    if v == word.True {
        return some(try NamedAtomKey(mut *h, atoms, "true"))
    }
    if v == word.False {
        return some(try NamedAtomKey(mut *h, atoms, "false"))
    }
    // OCT: an Object (step 1) or a BigInt (BigInt::toString) is converted by the caller.
    return none
}

/// Allocation-free fast path of `ToPropertyKey`: returns the key of primitive `v` if found without allocating (a non-negative
/// int32, a Symbol, an atom or a String already forwarding to one), else none, and the caller converts it with
/// ToPropertyKey, which may intern, holding its own operands in rooted cells across that.
export KeyNoAlloc(cl: string.Cells, v: word.Value): ?PropertyKey {
    if word.IsInt32(v) && word.UnboxInt32(v) >= 0 {
        return some(PropertyKey.Index(i: Cast[u32](word.UnboxInt32(v))))
    }
    if word.IsSymbol(v) {
        return some(PropertyKey.Named(k: SymbolPropertyKey(cl, word.RefIndex(v))))
    }
    if !word.IsString(v) {
        return none
    }
    r := cl.Unthin(word.RefIndex(v))
    flags := cl.Flags(r)
    if (flags & string.FlagAtom) == 0 {
        return none
    }
    return some(AtomKey(cl, r, flags))
}

/// The `KeySource` over real keys: each descriptor key is an atom or a symbol cell, read from the cage through
/// the caller's view.
export struct CellKeys {
    /// The cluster secret, for an index atom's keyed mix (HS2).
    export secret: hash.Secret
}

impl KeySource for CellKeys {
    Key(&self, cl: string.Cells, key: u32): PropKey {
        if symbol.IsSymbol(cl, key) {
            return SymbolPropertyKey(cl, key)
        }
        // HS1's table hash of an atom: for a name, word 1, the hash `AtomPropertyKey` gives it. A descriptor never
        // names an array-index atom (PR1: an index is held as a number), and if one did its index would be mixed (HS2).
        return AtomName(key, cl.CachedInfo(key, cl.Flags(key)).Key(self.secret))
    }

    Word(&self, cl: string.Cells, key: u32): word.Value {
        if symbol.IsSymbol(cl, key) {
            return word.EncodeSymbolUnchecked(key)
        }
        return word.EncodeStringUnchecked(key)
    }
}
