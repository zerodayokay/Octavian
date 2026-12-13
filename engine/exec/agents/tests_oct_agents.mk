// Why: the synthetic "octavian:agents" module seam, isolated cache counter, and AgentTerminatedError must work inside oct_exec.agents.
// What: RejectAgentSpecifier, TestExecOctAgentsBody, and a unit test checking cache hits, Error formatting, and HostLoadImportedModule bypass.
// How: toggles env.jobs module flags and checks ResolveModuleNamespace against the installed module resolver.

import oct_heap.halo
import oct_heap.word
import oct_object.cell
import oct_object.string
import runtime
import std.dyn

// Unit tests inside oct_exec.agents (isolated cache hit counter, `HostLoadImportedModule` hook bypass,
// `AgentTerminatedError`, and teardown check).

test "L6-08 exec: A11 isolated cache counter and octavian:agents module seam" (sys: &System) {
    Assert(try WithPubEnv(sys, 33_554_432, 8192, 256, 4096, TestExecOctAgentsBody))
}

// Throw the actual specifier so a missing resolver cannot pass this test.
RejectAgentSpecifier(
    host: ?dyn.SharedRef, ctx: u64, env: mut runtime.Env, referrer: u32,
    spec: word.Value, attrs: word.Value, id: mut u32,
): runtime.HostModuleStatus {
    _ = host
    _ = ctx
    _ = referrer
    _ = attrs
    _ = id
    env.s.agent_cx.pending = spec
    return runtime.HostModuleStatus.Throw
}

TestExecOctAgentsBody(
    env: mut runtime.Env,
    a: &Arena,
    pub_pool: &halo.PublicBlockPool,
    hasher: &cell.AgentHashGen,
    ck: mut string.Checks,
) {
    _ = pub_pool
    _ = hasher
    // 1. `runtime.RecordIsolatedCacheHit` debug counter.
    h0 := env.jobs.IsolatedCacheHits()
    runtime.RecordIsolatedCacheHit(env)
    ck.That(env.jobs.IsolatedCacheHits() == h0 +% 1)

    // 2. `CreateAgentTerminatedError` creates Error object with `.name === "AgentTerminatedError"`.
    err_v := CreateAgentTerminatedError(env)
    ck.That(word.IsObject(err_v))
    t := runtime.ReserveTopWith(env, &[err_v]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    n_atom := env.s.InternBytes(env.atoms, "name".AsBytes()) else { 0 }
    nv := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), n_atom)
    ck.That(word.IsString(nv))
    ck.That((ReadUtf8(env, a, nv) else { "" }) == "AgentTerminatedError")

    // 3. Synthetic `"octavian:agents"` interception BEFORE `HostLoadImportedModule` hook.
    env.jobs.SetOctAgentsBuilder(some(BuildOctAgentsNamespace))
    env.module_hooks = some(runtime.HostModuleHooks(
        host: none, ctx: 0, resolve_module: some(RejectAgentSpecifier), load_module: none,
        init_import_meta: none, import_dynamic: none, ensure_can_compile_strings: none,
    ))
    env.jobs.SetAgentsModule(true)
    ns_on := runtime.ResolveModuleNamespace(env, "octavian:agents")
    ck.That(word.IsObject(ns_on))

    // 4. When `agents_module == false`, `"octavian:agents"` forwards to `HostLoadImportedModule`.
    env.jobs.SetAgentsModule(false)
    ns_off := runtime.ResolveModuleNamespace(env, "octavian:agents")
    ck.That(ns_off == word.Exc)
    thrown := runtime.TakePending(env)
    ck.That((ReadUtf8(env, a, thrown) else { "" }) == "octavian:agents")
}
