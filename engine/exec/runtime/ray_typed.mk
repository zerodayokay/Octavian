// Why: TypedArrays have no dense elements store on the view itself.
// What: Fixed, unshared numeric view access for monomorphic keyed sites.
// How: Check the live view, current backing and bounds on every hit. A
// changed offset or backing has to update Helios feedback via the miss path.

import ic
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.value

CachedNumericView(env: &Env, site: &ic.KeyedIcSite, obj: u32, sid: u32, index: u32): ?TypedArrayWitness {
    entry := site.entries[0]
    if entry.shape_id != sid || entry.elem_kind < elements.KindTypedFirst || entry.elem_kind > elements.KindTypedLast {
        return none
    }
    kind := env.ss.GetShape(sid).instance_type
    if !cell.IsTypedArrayType(kind) || IsBigIntTypedArray(kind) {
        return none
    }
    w := MakeTypedArrayWitness(env, obj, kind)
    if w.buf_shape != site.buf_shape_id || w.byte_offset != u64(site.ta_byte_off) ||
        w.is_shared || w.resizable || (w.backing & NonHeapBacking) != 0 || u64(index) >= TaWitnessLength(&w) {
        return none
    }
    return some(w)
}

CachedTypedRead(env: mut Env, site: &ic.KeyedIcSite, obj: u32, sid: u32, index: u32): ?word.Value {
    w := CachedNumericView(&*env, site, obj, sid, index) else { return none }
    shift := ElemShift(w.inst_type)
    pos := w.byte_offset +% (u64(index) << shift)
    bits := TaReadLocalBits(&*env, &w, pos, shift) else { return none }
    return some(TaDecodeBits(env, w.inst_type, bits))
}

CachedTypedWrite(env: &Env, site: &ic.KeyedIcSite, obj: u32, sid: u32, index: u32, v: word.Value): bool {
    // Coercion can resize, detach or throw even when the index is invalid.
    if !word.IsNumber(v) || !site.entries[0].writable {
        return false
    }
    w := CachedNumericView(env, site, obj, sid, index) else { return false }
    shift := ElemShift(w.inst_type)
    pos := w.byte_offset +% (u64(index) << shift)
    raw := TaEncodeBits(w.inst_type, value.NumberValue(v), 0)
    return TaWriteLocalBits(env, &w, pos, shift, raw)
}
