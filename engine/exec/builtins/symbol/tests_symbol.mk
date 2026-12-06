// Why: Symbol creation, global symbol registry deduplication, Symbol.keyFor, and Symbol.prototype methods must work both standalone and wired into runtime.Env.
//
// What: Tests for Symbol(), Symbol.for(), Symbol.keyFor(), description/toString/valueOf, and Env-wired registry/root_scope execution.
//
// How: Exercises direct helper calls and native invocations over an isolated runtime.Env.

import builtins.object
import oct_heap.halo
import oct_heap.word
import oct_object.cell
import oct_object.realm
import oct_object.string
import oct_object.symbol
import runtime
import stdrt = std.runtime

const Natives: [6]runtime.NativeFn = [KeyForNative, DescriptionNative, ToStringNative, ValueOfNative, SymbolConstructorNative, SymbolForNative]

SymbolBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    var pinned := halo.PinnedSymbolAllocator.New(a, 1, 3)
    defer pinned.Close()
    hasher := cell.AgentHashGen.New(env.s.state, 1, env.s.secret)
    var registry := symbol.SymbolRegistry.New(env.s.pool) else {
        ck.That(false)
        return
    }
    defer registry.Release(env.s.pool)
    desc := object.Str(env, "tag") else {
        ck.That(false)
        return
    }
    // Symbol(description): two calls make two symbols; `new Symbol` is a TypeError.
    s1 := SymbolConstructor(env, mut pinned, &hasher, word.Undefined, desc)
    s2 := SymbolConstructor(env, mut pinned, &hasher, word.Undefined, desc)
    ck.That(word.IsSymbol(s1) && word.IsSymbol(s2) && s1 != s2)
    ck.That(object.ThrewOf(env, SymbolConstructor(env, mut pinned, &hasher, s1, desc), realm.IntrinsicId.TypeErrorProto))
    bare := SymbolConstructor(env, mut pinned, &hasher, word.Undefined, word.Undefined)
    // toString, description and valueOf, on the symbol and on its wrapper.
    ck.That(object.IsStr(env, object.CallNative(env, 2, s1, object.NoValues[..]), "Symbol(tag)"))
    ck.That(object.IsStr(env, object.CallNative(env, 2, bare, object.NoValues[..]), "Symbol()"))
    ck.That(object.IsStr(env, object.CallNative(env, 1, s1, object.NoValues[..]), "tag") && object.CallNative(env, 1, bare, object.NoValues[..]) == word.Undefined)
    w := runtime.ToObject(env, s1)
    ck.That(object.CallNative(env, 3, w, object.NoValues[..]) == s1 && object.CallNative(env, 3, s1, object.NoValues[..]) == s1)
    ck.That(object.ThrewOf(env, object.CallNative(env, 3, desc, object.NoValues[..]), realm.IntrinsicId.TypeErrorProto))
    // Symbol.for: one symbol per key, which keyFor gives back; an unregistered symbol has no key.
    f1 := SymbolFor(env, &registry, &hasher, desc)
    other := object.Str(env, "tag") else {
        ck.That(false)
        return
    }
    f2 := SymbolFor(env, &registry, &hasher, other)
    ck.That(word.IsSymbol(f1) && f1 == f2 && f1 != s1)
    ck.That(object.IsStr(env, object.CallNative(env, 0, word.Undefined, [f1][..]), "tag"))
    ck.That(object.CallNative(env, 0, word.Undefined, [s1][..]) == word.Undefined)
    ck.That(object.ThrewOf(env, object.CallNative(env, 0, word.Undefined, [desc][..]), realm.IntrinsicId.TypeErrorProto))
}

test "L1-75 Symbol, Symbol.for over the registry, Symbol.keyFor and Symbol.prototype (ECMA-262 20.4; SY2)" (sys: &System) {
    Assert(try object.WithEnv(sys, Natives[..], SymbolBody))
}

EnvWiredSymbolBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    var pinned := halo.PinnedSymbolAllocator.New(a, 1, 3)
    defer pinned.Close()
    hasher := cell.AgentHashGen.New(env.s.state, 1, env.s.secret)
    var registry := symbol.SymbolRegistry.New(env.s.pool) else {
        ck.That(false)
        return
    }
    defer registry.Release(env.s.pool)
    var rs := stdrt.RootScope.New()
    defer rs.Free()
    var sub := runtime.Env(
        s: mut *env.s,
        pk: env.pk,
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
        tier: env.tier,
        first_glint_budget: env.first_glint_budget,
        natives: env.natives,
        out: mut *env.out,
        script: env.script,
        scratch: env.scratch,
        jobs: mut *env.jobs,
        trusted_rem: mut *env.trusted_rem,
        types: env.types,
        after_collect: env.after_collect,
        proxy: env.proxy,
        clock: env.clock,
        symbol_reg: some(&registry),
        hash_gen: some(&hasher),
        pinned_syms: some(mut pinned),
        random_state: env.random_state,
        global_object: env.global_object,
        root_scope: some(&rs),
        interrupt_hooks: env.interrupt_hooks,
        host_event_loop: env.host_event_loop,
        module_hooks: env.module_hooks,
    )

    d := object.Str(mut sub, "wired") else {
        ck.That(false)
        return
    }
    s1 := object.CallNative(mut sub, 4, word.Undefined, [d][..])
    s2 := object.CallNative(mut sub, 4, word.Undefined, [d][..])
    ck.That(word.IsSymbol(s1) && word.IsSymbol(s2) && s1 != s2)
    f1 := object.CallNative(mut sub, 5, word.Undefined, [d][..])
    f2 := object.CallNative(mut sub, 5, word.Undefined, [d][..])
    ck.That(word.IsSymbol(f1) && f1 == f2 && f1 != s1)
    ck.That(object.IsStr(mut sub, object.CallNative(mut sub, 0, word.Undefined, [f1][..]), "wired"))
}

test "O07A Symbol() and Symbol.for() natives wired to env.pinned_syms, symbol_reg, hash_gen, and root_scope" (sys: &System) {
    Assert(try object.WithEnv(sys, Natives[..], EnvWiredSymbolBody))
}
