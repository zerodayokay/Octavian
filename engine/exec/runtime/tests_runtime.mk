// Why: TierHooks.Default must return safe no-op stubs and TierHooks.Enter must pass the
// live Env and context through to the installed JIT entry hook.
// What: unit tests for TierHooks.Default and TierHooks.Enter.
// How: exercises default hook calls without a JIT backend and verifies custom enter_fn
// invocation with matching ctx, code_addr, and fp.

import oct_heap.cx
import oct_heap.word
import oct_object.realm
import oct_object.string

test "TierHooks default stub provides safe no-op compiler/regex/worker hooks (L-249)" {
    Assert(Layer() >= 1)
    var c := cx.NewCx()
    hooks := TierHooks.Default()
    hooks.OnBudget(mut c, 0)
    Assert(hooks.OsrEntry(&c, 0, 0) == 0)
    Assert(!hooks.CompileRegex(1))
    Assert(hooks.RunRegex(1, 0, 0) == -1)
    Assert(!hooks.WorkerStep())
}

TestTierEnter(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    var hooks := TierHooks.Default()
    ck.That(hooks.Enter(env, 0, 0) == word.Exc)
    ck.That(IsErrorOf(env, realm.IntrinsicId.ErrorProto))
    hooks.ctx = 42
    hooks.enter_fn = TestTierEnterHook
    ck.That(hooks.Enter(env, 16, 24) == word.Term)
    ck.That(env.s.agent_cx.pending == word.Undefined)
}

TestTierEnterHook(ctx: uint, env: mut Env, code_addr: uint, fp: u64): word.Value {
    env.s.agent_cx.pending = word.Undefined
    return if ctx == 42 && code_addr == 16 && fp == 24 { word.Term } else { word.Exc }
}

test "TierHooks entry takes the live Env (L-424)" (sys: &System) {
    Assert(try WithEnv(sys, TestTierEnter))
}
