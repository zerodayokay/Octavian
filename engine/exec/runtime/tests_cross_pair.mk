// Why: pairing an agent Cx with another block's AgentPoke token must be rejected at every
// runtime entry point rather than corrupting foreign agent state.
// What: unit test verifying cross-pair rejection on Env heap and poke operations.
// How: swaps Env.pk with a foreign AgentPoke token and confirms CallFunction and
// TermPending refuse access without panicking or mutating foreign interrupts.

import oct_base.sync
import oct_heap.trusted
import oct_heap.word
import oct_object.realm
import oct_object.string

// TERM's bit in the interrupt word.
const CrossTermBit: u32 = 1

// Calls undefined over `env`: true when the call throws an internal error (its Heap mint refused) and `refused`, or
// runs and throws another error (undefined is not callable: a TypeError) and not `refused`. Clears the exception.
CallThrows(env: mut Env, refused: bool): bool {
    var no_args: [0]word.Value = []
    w := Call(env, word.Undefined, word.Undefined, &no_args)
    p := env.s.agent_cx.pending
    internal := p == PlaceholderError(ErrorKind.Internal) || (word.IsObject(p) && GetPrototypeOf(env, word.RefIndex(p)) == env.realm.GetIntrinsic(realm.IntrinsicId.ErrorProto))
    env.s.agent_cx.pending = word.Undefined
    return w == word.Exc && internal == refused
}

// The checks over an environment that holds `env`'s Cx and `tb`, another block's token, with that block's TERM raised.
CrossPairChecks(env: mut Env, tb: trusted.AgentPoke, ck: mut string.Checks) {
    // StartAgentLimits refuses the pair and writes nothing.
    limit := env.s.agent_cx.stack_limit
    ck.That(!StartAgentLimits(mut *env.s.agent_cx, tb, &*env.vs) && env.s.agent_cx.stack_limit == limit)
    var sy := sync.EngineSync.New()
    _ = tb.RaiseForTest(mut sy, CrossTermBit)
    own := env.pk
    var cross := Env(
        s: mut *env.s,
        pk: tb,
        cycle: mut *env.cycle,
        ss: env.ss,
        agent: env.agent,
        atoms: env.atoms,
        realm: mut *env.realm,
        names: env.names,
        call: env.call,
        vs: mut *env.vs,
        code: mut *env.code,
        ray: env.ray,
        tier: none,
        first_glint_budget: none,
        natives: env.natives,
        out: mut *env.out, embed_buf: mut *env.embed_buf,
        script: none,
        scratch: env.scratch,
        jobs: mut *env.jobs,
        trusted_rem: mut *env.trusted_rem,
        types: env.types,
        after_collect: env.after_collect,
        proxy: env.proxy,
        clock: env.clock,
        symbol_reg: env.symbol_reg,
        hash_gen: env.hash_gen,
        pinned_syms: none,
        random_state: env.random_state,
        global_object: env.global_object,
        root_scope: env.root_scope,
        interrupt_hooks: env.interrupt_hooks,
        host_event_loop: env.host_event_loop,
        module_hooks: env.module_hooks,
    )
    // The builtins' poll sees nothing of the other block's TERM, and the test raise reaches no agent.
    ck.That(tb.Has(CrossTermBit) && !TermPending(&cross))
    RaiseTermForTest(&cross)
    ck.That(!own.Has(CrossTermBit))
    // Every Heap mint is refused: the call is an internal error and runs nothing.
    ck.That(CallThrows(mut cross, true))
    // `pk` stays writable: the true token makes the pair whole again, and the call runs.
    cross.pk = own
    ck.That(CallThrows(mut cross, false))
    // Written back to the other token, the next use refuses it again.
    cross.pk = tb
    ck.That(CallThrows(mut cross, true) && !TermPending(&cross))
    // RunIn's safepoint comes before its Heap mint. It must refuse the pair before acting on the collection request.
    cross.s.nursery.Attach(cross.s.c, mut *cross.s.agent_cx)
    cross.s.agent_cx.collect_due = 1
    collections := CollectionCount(&cross)
    ck.That(TestRayEntry.RunIn(mut cross, 0, 0) == word.Exc)
    ck.That(cross.s.agent_cx.collect_due == 1 && CollectionCount(&cross) == collections)
    cross.s.agent_cx.collect_due = 0
    cross.s.agent_cx.pending = word.Undefined
    // The fixture's own environment, the true pair, still runs.
    ck.That(CallThrows(env, false))
}

CrossPairBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    var other := trusted.AgentBlock.NewUnpublished() else {
        ck.That(false)
        return
    }
    views := other.Split()
    CrossPairChecks(env, views.AgentPoke(), mut *ck)
    _ = other.Free()
}

test "R2-Q1: an environment from a cross pair is refused at every use of the pair (L-390, L-404 (2))" (sys: &System) {
    Assert(try WithEnv(sys, CrossPairBody))
}
