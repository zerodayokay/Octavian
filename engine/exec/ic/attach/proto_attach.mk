// Why: property reads on prototype chains and optional-chaining sites need IC stubs that guard prototype-chain validity cells and populate the prototype lookup cache.
// What: AttachGetNamedProto and AttachGetNamedOpt, plus helpers PromotePrototypeShape, FindProtoInlineData, and FindAbsentProtoChain.
// How: walks up to MaxAttachProtoHops plain prototypes, promotes visited prototypes with ShapeFlagIsPrototype, records hits/misses in ProtoLookupCache, and publishes compiled StubRecord entries.

import ic
import oct_front.spectrum.ops
import oct_heap.cage
import oct_heap.word
import oct_object.prop
import oct_object.shape
import runtime
import std.atomic

/// Matched prototype-chain inline data slot for `GetNamed` / `GetNamedOpt` `proto-inline-slot`.
struct ProtoInlineMatch {
    recv_shape_id: u32
    chain_cell: u32
    hops: u64
    byte_off: u64
}

// Ensures prototype object `proto_idx` carries `ShapeFlagIsPrototype` so layout/prototype mutations invalidate chain cells.
PromotePrototypeShape(env: mut runtime.Env, proto_idx: u32, cur_sid: u32): ?u32 {
    rec := env.ss.GetShape(cur_sid)
    if !rec.IsValid() || !IsPlainIcShape(&rec) {
        return none
    }
    if (rec.flags & shape.ShapeFlagIsPrototype) != 0 {
        return some(cur_sid)
    }
    promoted := env.ss.PrototypeShape(env.agent, cur_sid) else {
        return none
    }
    var h := runtime.HeapOf(mut *env.s)
    if !h.SetShapeId(proto_idx, promoted) {
        return none
    }
    return some(promoted)
}

// Walks up to `MaxAttachProtoHops` plain prototypes from `obj` to locate an inline data property for `key`,
// promoting visited prototypes to `ShapeFlagIsPrototype` and populating `env.realm`'s `ProtoLookupCache`.
FindProtoInlineData(env: mut runtime.Env, obj: u32, key: prop.PropertyKey): ?ProtoInlineMatch {
    k := match key {
        .Named(k) { k }
        .Index(i: _) { return none }
    }
    cells := env.s.Cells()
    if !HasValidObjectHeader(cells.bt, obj) {
        return none
    }
    recv_sid := cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
    recv_rec := env.ss.GetShape(recv_sid)
    if !IsPlainIcShape(&recv_rec) {
        return none
    }
    if recv_rec.instance_type == shape.InstanceArray && k.word == word.EncodeStringUnchecked(env.names.length) {
        return none
    }
    if env.ss.LookupOwn(recv_sid, &recv_rec, k.Index(), k.hash).found.IsSome() {
        return none
    }

    var cur_rec := recv_rec
    var hop: u64 = 0
    for hop < u64(MaxAttachProtoHops) {
        p := env.realm.ResolveShapePrototype(&cur_rec, &*env.realm) else {
            return none
        }
        if !word.IsObject(p) {
            return none
        }
        p_idx := word.RefIndex(p)
        cells2 := env.s.Cells()
        if !HasValidObjectHeader(cells2.bt, p_idx) {
            return none
        }
        raw_sid := cells2.bt.CellLoadShapeId(cells2.c, p_idx, cage.ObjectHeaderBytes)
        p_sid := PromotePrototypeShape(env, p_idx, raw_sid) else {
            return none
        }
        p_rec := env.ss.GetShape(p_sid)
        hop = hop +% 1
        if p_rec.instance_type == shape.InstanceArray && k.word == word.EncodeStringUnchecked(env.names.length) {
            return none
        }
        if found := env.ss.LookupOwn(p_sid, &p_rec, k.Index(), k.hash).found {
            if (found.attrs & shape.AttrAccessor) != 0 {
                return none
            }
            loc := shape.ResolveSlot(&p_rec, found.slot)
            if !loc.is_inline {
                return none
            }
            chain_cell := env.realm.EnsureProtoChainCell() else {
                return none
            }
            env.realm.StoreProtoCache(recv_sid, k.Index(), chain_cell, Trunc[u16](hop), Trunc[u16](found.slot), true)
            return some(ProtoInlineMatch(
                recv_shape_id: recv_sid,
                chain_cell: chain_cell,
                hops: hop,
                byte_off: loc.inline_byte_offset,
            ))
        }
        cur_rec = p_rec
    }
    return none
}

// Verifies `key` is absent on `obj` and every plain prototype up to `null` (within `MaxAttachProtoHops`),
// promoting prototypes and recording the negative entry in `env.realm`'s `ProtoLookupCache`.
FindAbsentProtoChain(env: mut runtime.Env, obj: u32, key: prop.PropertyKey): ?(shape_id: u32, chain_cell: u32) {
    k := match key {
        .Named(k) { k }
        .Index(i: _) { return none }
    }
    cells := env.s.Cells()
    if !HasValidObjectHeader(cells.bt, obj) {
        return none
    }
    recv_sid := cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
    recv_rec := env.ss.GetShape(recv_sid)
    if !IsPlainIcShape(&recv_rec) {
        return none
    }
    if recv_rec.instance_type == shape.InstanceArray && k.word == word.EncodeStringUnchecked(env.names.length) {
        return none
    }
    if env.ss.LookupOwn(recv_sid, &recv_rec, k.Index(), k.hash).found.IsSome() {
        return none
    }

    var cur_rec := recv_rec
    var hop: int = 0
    for hop <= MaxAttachProtoHops {
        p := env.realm.ResolveShapePrototype(&cur_rec, &*env.realm) else {
            return none
        }
        if word.IsNull(p) {
            chain_cell := env.realm.EnsureProtoChainCell() else {
                return none
            }
            env.realm.StoreProtoCache(recv_sid, k.Index(), chain_cell, 0, 0, false)
            return some((shape_id: recv_sid, chain_cell: chain_cell))
        }
        if !word.IsObject(p) || hop == MaxAttachProtoHops {
            return none
        }
        p_idx := word.RefIndex(p)
        cells2 := env.s.Cells()
        if !HasValidObjectHeader(cells2.bt, p_idx) {
            return none
        }
        raw_sid := cells2.bt.CellLoadShapeId(cells2.c, p_idx, cage.ObjectHeaderBytes)
        p_sid := PromotePrototypeShape(env, p_idx, raw_sid) else {
            return none
        }
        p_rec := env.ss.GetShape(p_sid)
        if p_rec.instance_type == shape.InstanceArray && k.word == word.EncodeStringUnchecked(env.names.length) {
            return none
        }
        if env.ss.LookupOwn(p_sid, &p_rec, k.Index(), k.hash).found.IsSome() {
            return none
        }
        cur_rec = p_rec
        hop = hop + 1
    }
    return none
}

/// Attempts to attach a `GetNamed` IC stub including `proto-inline-slot` (case 1) at `(table, head)`.
export AttachGetNamedProto(
    a: &Arena,
    env: mut runtime.Env,
    table: &ic.StubTable,
    head: &atomic.Atomic[u32],
    receiver: word.Value,
    atom: u32,
): AttachOutcome {
    own := AttachGetNamed(a, &*env, table, head, receiver, atom)
    if own.kind != AttachOutcomeKind.Refused {
        return own
    }
    if !word.IsObject(receiver) {
        return own
    }
    key := prop.AtomPropertyKey(env.s.Cells(), atom)
    pm := FindProtoInlineData(env, word.RefIndex(receiver), key) else {
        return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
    }
    compiled := CompileIcCase(a, ops.Op.GetNamed, 1) else {
        return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
    }
    params: [4]u64 = [u64(pm.recv_shape_id), u64(pm.chain_cell), pm.hops, pm.byte_off]
    return PublishCompiledStub(table, head, &compiled, params[..])
}

/// Attempts to attach a `GetNamedOpt` IC stub (`own-inline-slot` case 1 or `proto-inline-slot` case 2; case 0 `nullish` is inline).
export AttachGetNamedOpt(
    a: &Arena,
    env: mut runtime.Env,
    table: &ic.StubTable,
    head: &atomic.Atomic[u32],
    receiver: word.Value,
    atom: u32,
): AttachOutcome {
    if !PrecheckAttachSite(table, head) {
        return AttachOutcome(kind: AttachOutcomeKind.Megamorphic, stub_index: ic.MegamorphicStub, case_id: ic.CaseMegamorphic)
    }
    if !word.IsObject(receiver) {
        return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
    }
    key := prop.AtomPropertyKey(env.s.Cells(), atom)
    if slot := FindOwnInlineData(&*env, word.RefIndex(receiver), key) {
        compiled := CompileIcCase(a, ops.Op.GetNamedOpt, 1) else {
            return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
        }
        params: [2]u64 = [u64(slot.shape_id), slot.byte_off]
        return PublishCompiledStub(table, head, &compiled, params[..])
    }
    if pm := FindProtoInlineData(env, word.RefIndex(receiver), key) {
        compiled := CompileIcCase(a, ops.Op.GetNamedOpt, 2) else {
            return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
        }
        params: [4]u64 = [u64(pm.recv_shape_id), u64(pm.chain_cell), pm.hops, pm.byte_off]
        return PublishCompiledStub(table, head, &compiled, params[..])
    }
    return AttachOutcome(kind: AttachOutcomeKind.Refused, stub_index: ic.GenericStub, case_id: ic.CaseGeneric)
}
