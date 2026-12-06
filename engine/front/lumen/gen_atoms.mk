// Why: compiled bytecode images must reference the running agent's interned atom IDs rather than
// unit-local parser atom IDs.
//
// What: ImageNoAtom, AtomMap (Of, String, Quasi, ResolveKnown), and IdentityAtoms.
//
// How: maps parser atom IDs, string literals, template chunks, and well-known property names to agent
// atom IDs before emission, falling back to identity mapping for standalone tests.

import prism

/// No atom: outside the agent's atom id space (atom ids are cage granule indexes, and no cell starts at the last
/// granule), what a constant or table names for "no atom" (a literal of an image made without a map, a nameless
/// function).
export const ImageNoAtom: u32 = 0xFFFF_FFFF

/// The agent's atoms of one parse unit, which the generator writes into its images (GenerateScriptWith). Empty
/// slices are the identity map, Prism's ids as they are (GenerateScript: the tests and the bytecode dump, whose
/// images run nowhere).
export view struct AtomMap {
    /// Per Prism atom id, the agent's atom; Prism's NoAtom (0) has ImageNoAtom.
    export ids: []u32
    /// Per string literal of `unit.lits.strings`, the agent's atom of its cooked string.
    export strings: []u32
    /// Per template chunk of `unit.lits.quasis`, the agent's atom of its cooked string (ImageNoAtom for none).
    export quasis: []u32
    /// The agent's atoms the generator synthesizes by name (spreads, classes, yield*, for-await, default export).
    export length: u32
    export prototype: u32
    export done: u32
    export value: u32
    export throw_atom: u32
    export return_atom: u32
    export default_atom: u32
}

/// The identity map over `empty`, an empty slice: Prism's ids as they are, literals with no atom.
export IdentityAtoms(empty: []u32): AtomMap from empty {
    return AtomMap(
        ids: empty,
        strings: empty,
        quasis: empty,
        length: prism.NoAtom,
        prototype: ImageNoAtom,
        done: ImageNoAtom,
        value: ImageNoAtom,
        throw_atom: ImageNoAtom,
        return_atom: ImageNoAtom,
        default_atom: ImageNoAtom,
    )
}

/// Resolves a synthetic well-known property name (`prototype`, `done`, `value`, `throw`, `return`, `default`):
/// prefers `self.Of(prism_atom)` when present in Prism's unit atoms, else the pre-interned agent atom in `AtomMap`.
export AtomMap.ResolveKnown(&self, prism_atom: u32, text: str): u32 {
    if prism_atom != prism.NoAtom {
        return self.Of(prism_atom)
    }
    if text == "prototype" {
        return self.prototype
    }
    if text == "done" {
        return self.done
    }
    if text == "value" {
        return self.value
    }
    if text == "throw" {
        return self.throw_atom
    }
    if text == "return" {
        return self.return_atom
    }
    if text == "default" {
        return self.default_atom
    }
    if text == "length" {
        return self.length
    }
    return ImageNoAtom
}

/// The agent's atom of Prism atom `a`.
export AtomMap.Of(&self, a: u32): u32 {
    if self.ids.Len() == 0 {
        return a
    }
    i := Cast[int](a)
    return if i < self.ids.Len() { self.ids[i] } else { ImageNoAtom }
}

/// The agent's atom of string literal `i`, ImageNoAtom when the map has none.
export AtomMap.String(&self, i: u32): u32 {
    return Nth(self.strings, i)
}

/// The agent's atom of template chunk `i`'s cooked string, ImageNoAtom when the map has none.
export AtomMap.Quasi(&self, i: u32): u32 {
    return Nth(self.quasis, i)
}

// Element `i` of `l`, ImageNoAtom past it.
Nth(l: []u32, i: u32): u32 {
    k := Cast[int](i)
    return if k < l.Len() { l[k] } else { ImageNoAtom }
}
