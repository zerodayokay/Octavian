// Why: root shapes must encode initial object flags from instance type and target callability/constructability without duplicate root entries.
// What: ShapeSpace.GetOrCreateRootShape and internal RootFlags / RootRecord helpers.
// How: derives extensibility, callability, constructor, exotic-get, and shared-immutable flags from RootShapeKey and interns cluster or agent-local roots lock-free.

import cell
import oct_heap.trusted
import oct_platform.vm

/// Returns the flags a root shape of `key` starts with, from `cell`'s instance-type predicates and the key's
/// target bits: a bound function has [[Construct]] when its target is a constructor
/// (BoundFunctionCreate step 5); a Proxy has [[Call]] when its target is callable (ProxyCreate step 7.a) and
/// [[Construct]] when its target is also a constructor (step 7.b).
RootFlags(key: &RootShapeKey): u16 {
    t := key.instance_type
    if IsSharedImmutableType(t) {
        // Shared structs, shared arrays, mutexes and conditions are sealed, cluster-shared and
        // never transition.
        return ShapeFlagSealed | ShapeFlagNoTransitions
    }
    var f := ShapeFlagExtensible
    if cell.IsFunctionType(t) || t == cell.InstanceBoundFunction {
        f = f | ShapeFlagCallable
    }
    if t == cell.InstanceFunction || t == cell.InstanceClassConstructor {
        f = f | ShapeFlagConstructor
    }
    if key.target_callable {
        f = f | ShapeFlagCallable
    }
    if key.target_constructs {
        f = f | ShapeFlagCallable | ShapeFlagConstructor
    }
    if cell.IsExoticGetType(t) {
        f = f | ShapeFlagExoticGet
    }
    if cell.IsTypedArrayType(t) {
        f = f | ShapeFlagIntegerIndexed
    }
    if key.html_dda {
        f = f | ShapeFlagIsHtmlDda
    }
    if key.immutable_proto {
        f = f | ShapeFlagImmutableProto
    }
    return f
}

RootRecord(key: &RootShapeKey): trusted.ShapeRecord {
    return trusted.ShapeRecord(
        instance_type: key.instance_type,
        flags: RootFlags(key),
        inline_cap: key.inline_cap,
        internal_words: key.internal_words,
        prop_count: 0,
        owner: key.owner,
        parent: trusted.InvalidShapeId,
        prototype: key.prototype,
        transition_key: 0,
        transition_kind: EdgeNone,
        transition_attrs: 0,
        realm_subspace: key.realm_subspace,
        field_feedback: 0,
        descriptors: trusted.NoDescArray,
    )
}

/// Returns the root shape of `key`, creating it on a miss (S2, S9, S12). A cluster key (owner 0) is interned in the
/// cluster's root table: of tasks racing to create it, the loser of the insert adopts the winner's shape and frees its
/// own. An agent-local key (its prototype is private) is in the agent's own root table, which `agent` must be.
export ShapeSpace.GetOrCreateRootShape(&self, agent: ?&AgentShapes, key: RootShapeKey): vm.Error!u32 {
    if key.instance_type == 0 || key.inline_cap > MaxInlineCap || (key.target_constructs && !ConstructsByTarget(key.instance_type)) || (key.target_callable && key.instance_type != cell.InstanceProxy) {
        fail vm.RangeError
    }
    if IsSharedImmutableType(key.instance_type) {
        if key.owner != 0 || key.html_dda {
            fail vm.RangeError
        }
        if key.instance_type == InstanceSharedStruct && key.internal_words != SharedStructFixedInternalWords {
            fail vm.RangeError
        }
        if key.instance_type == InstanceSharedArray && key.internal_words != SharedArrayFixedInternalWords {
            fail vm.RangeError
        }
        if key.instance_type == InstanceMutex && (key.inline_cap != 0 || key.internal_words != MutexFixedInternalWords) {
            fail vm.RangeError
        }
        if key.instance_type == InstanceCondition && (key.inline_cap != 0 || key.internal_words != ConditionFixedInternalWords) {
            fail vm.RangeError
        }
    }
    words := key.Words()
    if key.owner == 0 {
        if existing := self.roots.Get(words) {
            return existing
        }
        rec := RootRecord(&key)
        cand := try self.shapes.AllocShape(rec)
        res := self.roots.InsertIfAbsent(self.pool, words, cand) else err {
            _ = self.shapes.FreeShape(cand)
            fail err
        }
        if !res.inserted {
            _ = self.shapes.FreeShape(cand)
            return res.value
        }
        self.Published(none, cand, &rec)
        return cand
    }
    ag := agent else {
        fail vm.RangeError
    }
    if ag.Id() != key.owner {
        fail vm.RangeError
    }
    if existing := ag.FindRoot(words) {
        return existing
    }
    rec := RootRecord(&key)
    try ReserveObjectProto(agent, &rec)
    id := try self.shapes.AllocShape(rec)
    ag.AddRoot(words, id) else err {
        _ = self.shapes.FreeShape(id)
        fail err
    }
    self.Published(agent, id, &rec)
    return id
}
