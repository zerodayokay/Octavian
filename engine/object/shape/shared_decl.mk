// Why: SharedStruct, SharedArray, Atomics.Mutex, and Atomics.Condition require immutable cluster-shared shapes that never transition.
// What: ShapeSpace.CreateSharedStructShape, ShapeSpace.GetOrCreateSharedArrayShape, ShapeSpace.GetOrCreateMutexShape, and ShapeSpace.GetOrCreateConditionShape.
// How: interns shapes by evaluation token and field-key sequence (owner == 0, ShapeFlagSealed | ShapeFlagNoTransitions) and builds descriptor arrays upfront.

import oct_heap.trusted
import oct_platform.vm

// Cluster-shared immutable declaration shapes:
// - SharedStruct: made once per declaration evaluation, interned cluster-wide when an evaluation token is given,
//   with all declared fields packed upfront in its descriptor array, owner == 0, ShapeFlagSealed | ShapeFlagNoTransitions.
// - SharedArray, Mutex, Condition: built-in cluster-shared immutable shapes with zero transitions.

/// Key for interning a `shared struct` declaration evaluation cluster-wide (`eval_token != 0`).
struct SharedDeclKey {
    eval_token: u64
    prototype: u64
    fields_hash: u64
    prop_count: u32
    attrs: u8
}

HashSharedDeclKey(k: SharedDeclKey): u64 {
    var h := trusted.Mix64(k.eval_token ^ trusted.Mix64(k.prototype))
    h = trusted.Mix64(h ^ k.fields_hash)
    return trusted.Mix64(h ^ (u64(k.prop_count) | (u64(k.attrs) << 32)))
}

EqSharedDeclKey(a: SharedDeclKey, b: SharedDeclKey): bool {
    return a.eval_token == b.eval_token && a.prototype == b.prototype && a.fields_hash == b.fields_hash && a.prop_count == b.prop_count && a.attrs == b.attrs
}

HashFieldKeys(keys: []u32): u64 {
    var h: u64 = 0x5348_5244_4445_434C
    for k in keys {
        h = trusted.Mix64(h ^ u64(k))
    }
    return h
}

/// Returns true iff live shape `id` has the exact `prototype`, `attrs` and `field_keys` in declaration order.
ShapeSpace.MatchesSharedDecl(&self, id: u32, prototype: u64, field_keys: []u32, attrs: u8): bool {
    r := self.shapes.RefExact(id) else {
        return false
    }
    rec := r.Record()
    n := field_keys.Len()
    if rec.instance_type != InstanceSharedStruct || rec.owner != 0 || (rec.flags & ShapeFlagNoTransitions) == 0 {
        return false
    }
    if rec.prototype != prototype || Cast[int](rec.prop_count) != n || Cast[int](rec.inline_cap) != n {
        return false
    }
    if rec.descriptors.Len() < Trunc[u32](n) {
        return false
    }
    for i in 0..n {
        want := PackDescriptor(field_keys[i], attrs, Trunc[u32](i))
        if rec.descriptors.At(Trunc[u32](i)) != want {
            return false
        }
    }
    return true
}

/// Creates (and when `eval_token != 0`, interns cluster-wide) a `SharedStruct` immutable declaration shape (EX10,
/// fields): `owner == 0`, `ShapeFlagSealed | ShapeFlagNoTransitions`, `internal_words == 2` (64-bit
/// lock word + 32-bit identity hash), `inline_cap == field_keys.Len()`, `prop_count == field_keys.Len()`, and a
/// fresh `FeedbackBytes` run for its descriptors. Never transitions (`no transitions` invariant).
/// Refuses > MaxInlineCap fields, private/accessor/configurable attributes, or duplicate field keys with RangeError.
export ShapeSpace.CreateSharedStructShape(
    &self,
    eval_token: u64,
    prototype: u64,
    field_keys: []u32,
    attrs: u8,
): vm.Error!u32 {
    n := field_keys.Len()
    if n > Cast[int](MaxInlineCap) || (attrs & (AttrPrivate | AttrAccessor | AttrConfigurable)) != 0 {
        fail vm.RangeError
    }
    for i in 0..n {
        for j in (i + 1)..n {
            if field_keys[i] == field_keys[j] {
                fail vm.RangeError
            }
        }
    }
    decl_key := SharedDeclKey(
        eval_token: eval_token,
        prototype: prototype,
        fields_hash: HashFieldKeys(field_keys),
        prop_count: Trunc[u32](n),
        attrs: attrs,
    )
    if eval_token != 0 {
        if existing := self.shared_decls.Get(decl_key) {
            if self.shapes.RefExact(existing).IsSome() {
                if !self.MatchesSharedDecl(existing, prototype, field_keys, attrs) {
                    fail vm.RangeError
                }
                return existing
            }
            _ = self.shared_decls.CompareAndRemove(decl_key, existing)
        }
    }
    var descs := trusted.NoDescArray
    var fb_run := NoFeedbackRun
    if n > 0 {
        descs = try trusted.DescArray.NewCopy(&self.store, try DescCapFor(Trunc[u32](n)), trusted.NoDescArray, 0)
        for i in 0..n {
            _ = descs.TryAppend(Trunc[u32](i), PackDescriptor(field_keys[i], attrs, Trunc[u32](i)))
        }
        fb_run = try self.feedback_bytes.AllocRun(descs.Cap())
    }
    rec := trusted.ShapeRecord(
        instance_type: InstanceSharedStruct,
        flags: ShapeFlagSealed | ShapeFlagNoTransitions,
        inline_cap: Trunc[u8](n),
        internal_words: SharedStructFixedInternalWords,
        prop_count: Trunc[u16](n),
        owner: 0,
        parent: trusted.InvalidShapeId,
        prototype: prototype,
        transition_key: 0,
        transition_kind: EdgeNone,
        transition_attrs: 0,
        realm_subspace: 0,
        field_feedback: fb_run,
        descriptors: descs,
    )
    cand := try self.shapes.AllocShape(rec)
    if eval_token != 0 {
        res := self.shared_decls.InsertIfAbsent(self.pool, decl_key, cand) else err {
            _ = self.shapes.FreeShape(cand)
            fail err
        }
        if !res.inserted {
            _ = self.shapes.FreeShape(cand)
            if !self.MatchesSharedDecl(res.value, prototype, field_keys, attrs) {
                fail vm.RangeError
            }
            return res.value
        }
    }
    self.Published(none, cand, &rec)
    return cand
}

/// Returns the cluster-shared immutable shape for `SharedArray`, interned cluster-wide with
/// zero transitions.
export ShapeSpace.GetOrCreateSharedArrayShape(&self, prototype: u64): vm.Error!u32 {
    return try self.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceSharedArray, prototype, 0, SharedArrayFixedInternalWords, 0, 0))
}

/// Returns the cluster-shared immutable shape for `Atomics.Mutex`, interned cluster-wide with zero
/// JS fields and zero transitions.
export ShapeSpace.GetOrCreateMutexShape(&self, prototype: u64): vm.Error!u32 {
    return try self.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceMutex, prototype, 0, MutexFixedInternalWords, 0, 0))
}

/// Returns the cluster-shared immutable shape for `Atomics.Condition`, interned cluster-wide with
/// zero JS fields and zero transitions.
export ShapeSpace.GetOrCreateConditionShape(&self, prototype: u64): vm.Error!u32 {
    return try self.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceCondition, prototype, 0, ConditionFixedInternalWords, 0, 0))
}
