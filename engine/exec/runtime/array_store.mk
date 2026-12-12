// Why: Dense indexed appends can reuse spare capacity if the write cannot invoke user code.
// What: ProtosElementFree and TryAppendElement guard array builtins and keyed stores.
// How: Read the live prototype chain and both lengths, then publish one barriered slot without allocating.

import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.shape

/// True when no object on `obj`'s prototype chain holds an element or is exotic for its elements, so a hole or an
/// index past the end reads `undefined` and a write there finds no setter: a walk of the (short) chain, one shape and
/// one store header per prototype, in place of the no-elements protector.
// OCT: VC6's no-elements protector is not broken by the define paths yet, so the chain is checked here; when L1-64's
// defines invalidate it, this becomes one protector read.
// each step reads the object's header once (shape id, kind byte and elements index, one HV4 check) and its
// shape once (flags and prototype word), where GetPrototypeOf, LookAt and ReadStore each read them again; a prototype
// with no store (elements index 0) holds no element without its store header being read. Reads only, no safepoint.
export ProtosElementFree(env: &Env, obj: u32): bool {
    hdr := env.s.bt.ReadCell(env.s.c, obj, cage.ObjectHeaderBytes) else {
        return false
    }
    var rec := env.ss.GetShape(hdr.U32(cage.OffShapeId))
    for {
        if rec.instance_type == cell.InstanceProxy {
            // A Proxy receiver's [[GetPrototypeOf]] is a trap: the generic path runs it.
            return false
        }
        p := ResolveProtoParts(&*env.realm, &*env.jobs, &rec) else {
            // A prototype no realm resolves takes the generic path, which reports it.
            return false
        }
        if !word.IsObject(p) {
            return !word.IsSentinel(p)
        }
        cur := word.RefIndex(p)
        ph := env.s.bt.ReadCell(env.s.c, cur, cage.ObjectHeaderBytes) else {
            return false
        }
        rec = env.ss.GetShape(ph.U32(cage.OffShapeId))
        kind := ph.U8(cage.OffAux8) & cage.KindMask
        if rec.instance_type == cell.InstanceProxy || !elements.IsLatticeKind(kind) ||
            (rec.flags & (shape.ShapeFlagExoticGet | shape.ShapeFlagIntegerIndexed)) != 0 {
            return false
        }
        store := ph.U32(cage.OffElements)
        if store != 0 {
            header := env.s.bt.ReadCell(env.s.c, store, elements.StoreHeaderBytes) else {
                return false
            }
            if header.U32(elements.OffStoreLength) != 0 {
                return false
            }
        }
    }
}

// ECMA-262 10.4.2.1 Array [[DefineOwnProperty]] and 10.1.9.2 OrdinarySetWithOwnDescriptor.
// The IC matched a writable, plain array shape and a value that fits the dense element kind.
// Length may be read-only, the receiver may have been sealed, or the prototypes may have
// gained an indexed setter since the site warmed. Adding a slot must recheck all three.
TryAppendElement(env: mut Env, obj: u32, sid: u32, idx: u32, val: word.Value): bool {
    rec := env.ss.GetShape(sid)
    if rec.instance_type != cell.InstanceArray || !shape.LengthWritable(rec.flags) ||
        (rec.flags & (shape.ShapeFlagExtensible | shape.ShapeFlagIsPrototype | shape.ShapeFlagHasWatched)) != shape.ShapeFlagExtensible {
        return false
    }
    if !ProtosElementFree(&*env, obj) {
        return false
    }
    return AppendToStore(mut HeapOf(mut *env.s), obj, idx, val)
}

// No script or allocation occurs while a raw slot value and the checked view are live.
AppendToStore(h: mut elements.ObjectHeap, obj: u32, idx: u32, val: word.Value): bool {
    if elements.ArrayLength(&*h, obj) != idx {
        return false
    }
    var sv := elements.ReadStore(&*h, obj)
    if !elements.IsLatticeKind(sv.kind) || sv.len != idx || sv.start >= sv.cap || idx >= sv.cap -% sv.start {
        return false
    }
    // WriteSlot updates the presence bitmap of a holey Int32 store and applies
    // normal overwrite barriers to all reference-bearing slots, including after shift.
    if !elements.WriteSlot(h, &sv, sv.start +% idx, val, false) {
        return false
    }
    length := idx +% 1
    return elements.SetStoreLength(&*h, mut sv, length) && elements.SetArrayLengthField(h, obj, length)
}
