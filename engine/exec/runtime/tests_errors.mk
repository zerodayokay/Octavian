// Why: runtime throw helpers must construct realm-specific Error objects with exact
// prototypes, own message strings, and minimal heap allocation.
// What: unit tests for ThrowIn, ThrowNamed, NewError, and VM stack overflow RangeError.
// How: verifies each ErrorKind prototype across multiple realms and measures nursery and
// old-space growth for a single throw.

import oct_heap.word
import oct_object.realm
import oct_object.shape
import oct_object.string

/// Each kind's error: EXC with an object pending (CT9.1's one-compare test holds), whose prototype is the current
/// realm's %NativeError.prototype% and whose own `message` is the text, writable, configurable, not enumerable.
KindsBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    kinds := [ErrorKind.TypeError, ErrorKind.RangeError, ErrorKind.ReferenceError, ErrorKind.SyntaxError, ErrorKind.UriError, ErrorKind.EvalError]
    protos := [realm.IntrinsicId.TypeErrorProto, realm.IntrinsicId.RangeErrorProto, realm.IntrinsicId.ReferenceErrorProto, realm.IntrinsicId.SyntaxErrorProto, realm.IntrinsicId.UriErrorProto, realm.IntrinsicId.EvalErrorProto]
    km := Key(env, "message") else {
        ck.That(false)
        return
    }
    for i in 0..6 {
        w := ThrowIn(env, kinds[i], "went wrong")
        ck.That(w == word.Exc && word.IsSentinel(w) && IsErrorOf(env, protos[i]) && PendingMessageIs(env, "went wrong"))
        e := word.RefIndex(env.s.agent_cx.pending)
        d := (GetOwnProperty(env, e, km) else { none }) else {
            ck.That(false)
            return
        }
        ck.That(IsDataDescriptor(&d) && d.attrs == (shape.AttrWritable | shape.AttrConfigurable))
        // The prototypes differ per kind, so no kind's error passes for another's.
        ck.That(!IsErrorOf(env, protos[(i + 1) % 6]))
    }
    // Internal errors materialize as real Error objects in the realm (never negative integer sentinels).
    ck.That(ThrowIn(env, ErrorKind.Internal, "x") == word.Exc && IsErrorOf(env, realm.IntrinsicId.ErrorProto) && PendingMessageIs(env, "x"))
    // A name joins its message in one string (ThrowNamed).
    name := Atom(env, "someName") else {
        ck.That(false)
        return
    }
    ck.That(ThrowNamed(env, ErrorKind.ReferenceError, name, " is not defined") == word.Exc && PendingMessageIs(env, "someName is not defined"))
}

test "L1-115 CT9.1 with real objects: each throw helper's Error has its realm's prototype and its message" (sys: &System) {
    Assert(try WithEnv(sys, KindsBody))
}

FramePushErrorBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    sp := env.s.agent_cx.vm_sp
    limit := env.s.agent_cx.vm_limit
    want := limit + 8
    ck.That(GrowVmStackForEntry(env, want) == 0)
    ck.That(env.s.agent_cx.vm_limit >= want && env.s.agent_cx.vm_sp == sp)
    ck.That(env.s.agent_cx.pending == word.Undefined)
    committed := env.vs.CommittedBytes()
    outside := env.vs.ReserveBytes()
    ck.That(GrowVmStackForEntry(env, outside) == word.Exc)
    ck.That(IsErrorOf(env, realm.IntrinsicId.RangeErrorProto))
    ck.That(PendingMessageIs(env, "Maximum call stack size exceeded"))
    ck.That(env.vs.CommittedBytes() == committed && env.s.agent_cx.vm_sp == sp)
}

test "compiled FramePush grows the VM stack or leaves a realm RangeError (CT1.7)" (sys: &System) {
    Assert(try WithEnv(sys, FramePushErrorBody))
}

/// Two realms (two subspaces, S4) each throw with their own %TypeError.prototype%.
TwoRealmsBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    var r2 := realm.Realm.New(fx.a, env.ss, none, 2, 1, TestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), TestSecret) else {
        ck.That(false)
        return
    }
    defer r2.Release()
    var env2 := Env(s: mut *env.s, pk: env.pk, cycle: mut *env.cycle, ss: env.ss, agent: env.agent, atoms: env.atoms, realm: mut r2, names: env.names, call: env.call, vs: mut *env.vs, code: mut *env.code, ray: env.ray, tier: env.tier, first_glint_budget: none, natives: env.natives, out: mut *env.out, embed_buf: mut *env.embed_buf, script: none, scratch: env.scratch, jobs: mut *env.jobs, trusted_rem: mut *env.trusted_rem, types: env.types, after_collect: env.after_collect, proxy: env.proxy, clock: env.clock, symbol_reg: env.symbol_reg, hash_gen: env.hash_gen, pinned_syms: none, random_state: env.random_state, global_object: env.global_object, root_scope: env.root_scope, interrupt_hooks: env.interrupt_hooks, host_event_loop: env.host_event_loop, module_hooks: env.module_hooks)
    ck.That(InstallTestIntrinsics(mut env2) else { false })
    p2 := env2.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto)
    ck.That(ThrowIn(mut env2, ErrorKind.TypeError, "two") == word.Exc && IsErrorOf(mut env2, realm.IntrinsicId.TypeErrorProto))
    e2 := env2.s.agent_cx.pending
    ck.That(ThrowIn(env, ErrorKind.TypeError, "one") == word.Exc && IsErrorOf(env, realm.IntrinsicId.TypeErrorProto))
    e1 := env.s.agent_cx.pending
    p1 := env.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto)
    // Different objects with different prototypes, and different shapes: one per subspace (S4, S9).
    var h := HeapOf(mut *env.s)
    ck.That(p1 != p2 && e1 != e2 && h.ShapeId(word.RefIndex(e1)) != h.ShapeId(word.RefIndex(e2)))
    ck.That(env.ss.GetShape(h.ShapeId(word.RefIndex(e2))).realm_subspace == 1)
}

test "L1-115: two realms each throw with their own prototype" (sys: &System) {
    Assert(try WithEnv(sys, TwoRealmsBody))
}

/// A throw allocates the Error object and its message string and nothing else: the nursery grows by the
/// message's flat string, and the old space by one Error cell between two marker objects.
AllocationBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    // Warm: the first throw makes the Error shape (trusted space, not the heap).
    _ = ThrowIn(env, ErrorKind.RangeError, "boom!")
    t0 := env.s.agent_cx.alloc_top
    _ = env.s.NewFlat("boom!".AsBytes()) else {
        ck.That(false)
        return
    }
    msg_bytes := env.s.agent_cx.alloc_top - t0
    c1 := NewObj(env) else {
        ck.That(false)
        return
    }
    c2 := NewObj(env) else {
        ck.That(false)
        return
    }
    per_obj := c2 - c1
    t1 := env.s.agent_cx.alloc_top
    m1 := NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(ThrowIn(env, ErrorKind.RangeError, "boom!") == word.Exc && IsErrorOf(env, realm.IntrinsicId.RangeErrorProto))
    m2 := NewObj(env) else {
        ck.That(false)
        return
    }
    e := word.RefIndex(env.s.agent_cx.pending)
    // One string in the nursery, of the message's size; one cell between the markers in the old space: the Error,
    // 40 bytes (two internal words and one slot) against a marker's 48.
    ck.That(env.s.agent_cx.alloc_top - t1 == msg_bytes && msg_bytes > 0)
    ck.That(per_obj > 0 && e == m1 + per_obj && u64(m2 - m1) * 48 == u64(per_obj) * (48 + 40))
}

test "L1-115: a throw allocates one Error object and its message string, nothing more" (sys: &System) {
    Assert(try WithEnv(sys, AllocationBody))
}
