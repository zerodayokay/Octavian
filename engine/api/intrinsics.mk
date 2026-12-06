// Why: realm installation needs an IntrinsicHeap adapter that allocates intrinsics and builtins directly in old space.
// What: IntrinsicHeapAdapter implementing builtins_gens.IntrinsicHeap over an agent heap, atom table, and builtin natives.
// How: pins atoms in env.atoms, writes initialized fields through Halo write barriers, and keeps realm references separate until install finishes.

import oct_exec.builtins.gens
import oct_exec.runtime
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.prop
import oct_object.shape
import oct_object.string
import oct_object.symbol

/// The installer's IntrinsicHeap over an agent's heap parts: atoms in the agent's atom
/// table, cells and builtin methods (named through the cluster's natives) in old space, for realm subspace
/// `subspace`; `types` lays out internal words by field kind.
view struct InstallHeap {
    s: mut string.StrHeap
    ss: &shape.ShapeSpace
    atoms: &string.AtomTable
    names: &runtime.Names
    well_known: &symbol.WellKnownSymbols
    natives: runtime.NativeTable
    types: &trusted.InstanceTypeTable
    subspace: u16
}

impl gens.IntrinsicHeap for InstallHeap {
    Atom(mut self, name: str): ?u32 {
        atom := self.s.InternBytes(self.atoms, name.AsBytes()) else {
            return none
        }
        return some(atom)
    }

    NewObject(mut self, shape_id: u32, rec: &trusted.ShapeRecord, internal: []word.Value): ?u32 {
        if internal.Len() != Cast[int](rec.internal_words) {
            return none
        }
        var h := runtime.HeapOf(mut *self.s)
        kind := if cell.IsFunctionType(rec.instance_type) { elements.KindPackedAny } else { elements.KindPackedInt32 }
        o := closure.NewObjectCell(mut h, shape_id, rec, kind, closure.NoSlots[..]) else {
            return none
        }
        // : a value word through the initializing barrier, a raw word as it is.
        desc := self.types.Get(rec.instance_type)
        for j in 0..internal.Len() {
            off := cell.InlineSlotOffset(0, Trunc[u32](Cast[u64](j)))
            stored := if desc.FieldKindAt(j) == trusted.FieldKindValue { h.InitValue(o.idx, o.size, off, internal[j]) } else { h.StoreRaw64(o.idx, o.size, off, internal[j]) }
            if !stored {
                return none
            }
        }
        return some(o.idx)
    }

    NewMethod(mut self, native: u32, name: str, length: u8, constructor: bool): ?word.Value {
        return self.NewMethodBytes(native, name.AsBytes(), length, constructor)
    }

    NewMethodBytes(mut self, native: u32, name: []u8, length: u8, constructor: bool): ?word.Value {
        atom := self.s.InternBytes(self.atoms, name) else {
            return none
        }
        var h := runtime.HeapOf(mut *self.s)
        f := runtime.NewBuiltinFunctionOn(mut h, self.ss, self.subspace, self.names, self.natives.Index(native), atom, u32(length), constructor) else {
            return none
        }
        return some(f)
    }

    NewAccessorPair(mut self, getter: word.Value, setter: word.Value): ?word.Value {
        var h := runtime.HeapOf(mut *self.s)
        pair := prop.NewAccessorPair(mut h, getter, setter) else {
            return none
        }
        return some(pair)
    }

    AccessorPairParts(&self, pair: u32): ?(get: word.Value, set: word.Value) {
        if self.ShapeOf(pair) != u32(cell.InstanceInternalAccessorPair) {
            return none
        }
        g := self.s.bt.CellLoadValue(self.s.c, pair, prop.AccessorPairBytes, 8)
        s := self.s.bt.CellLoadValue(self.s.c, pair, prop.AccessorPairBytes, 16)
        return some((get: g, set: s))
    }

    NativeIndex(&self, native: u32): u32 {
        return self.natives.Index(native)
    }

    InitSlot(mut self, obj: u32, rec: &trusted.ShapeRecord, slot: u32, v: word.Value): bool {
        if slot >= u32(rec.inline_cap) {
            return false
        }
        var h := runtime.HeapOf(mut *self.s)
        words := u32(rec.internal_words)
        return h.InitValue(obj, cell.ObjectCellSize(words, u32(rec.inline_cap)), cell.InlineSlotOffset(words, slot), v)
    }

    ShapeOf(&self, obj: u32): u32 {
        return self.s.bt.CellLoadShapeId(self.s.c, obj, cage.ObjectHeaderBytes)
    }

    WellKnownSymbolKey(&self, id: symbol.WellKnownId): u32 {
        return self.well_known.Get(id)
    }

    WellKnownSymbolValue(&self, id: symbol.WellKnownId): word.Value {
        return word.EncodeSymbolUnchecked(self.well_known.Get(id))
    }

    LoadWord(&self, obj: u32, rec: &trusted.ShapeRecord, j: u32): word.Value {
        words := u32(rec.internal_words)
        return self.s.bt.CellLoadValue(self.s.c, obj, cell.ObjectCellSize(words, u32(rec.inline_cap)), cell.InlineSlotOffset(0, j))
    }
}
