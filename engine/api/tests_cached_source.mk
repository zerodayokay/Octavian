// Why: Stringifying cached functions must reproduce the original text.
// What: Exercise both script and module cache hits in a persistent agent.
// How: Include synthetic constructors, nested functions and a computed key,
// then inspect the last live function after collecting the nursery.

import oct_exec.runtime
import oct_heap.word

const CachedSourceFixture = """
    (() => {
        class C { static /* ignored */ run() { return 42; } }
        function make() { return x => x + 1; }
        const obj = { [C.run]: make() };
        const fn = obj['run() { return 42; }'];
        if (fn(41) !== 42 || String(fn) !== 'x => x + 1') throw new Error('arrow');
        if (String(C) !== 'class C { static /* ignored */ run() { return 42; } }') throw new Error('class');
        globalThis.savedFunction = make;
    })();
"""

view struct SourceCacheState {
    a: &Arena
    ok: bool
}

ExerciseSourceCache(w: mut Inside, ok: mut bool) {
    var store := runtime.MemoryBytecodeCache.New(w.a)
    build := runtime.DefaultCacheBuildId()
    for name in ["fixture.js", "fixture.mjs"] {
        for _ in 0..2 {
            _ = runtime.ScriptEvaluationWithCache(mut w.env, &w.code, w.a, name, CachedSourceFixture, mut store, &build) else {
                return
            }
            // Both evaluations must install a new closure with identical text.
            result := w.Eval("check.js", """
                $262.gc();
                if (globalThis.last === savedFunction) throw new Error("reused function");
                globalThis.last = savedFunction;
                String(savedFunction) === 'function make() { return x => x + 1; }';
            """) else { return }
            if result != word.True {
                return
            }
        }
    }
    *ok = store.hits == 2 && store.misses == 2 && store.stores == 2 && store.corruptions == 0 &&
        (w.VerifyHeap() else { return }) == 0
}

RunSourceCache(e: mut Engine, sc: &Scope, state: mut SourceCacheState into sc) {
    before := e.LiveReservations()
    var cl := e.NewCluster(state.a, ClusterOptions.Default()) else { return }
    var ok := false
    leak := cl.Enter(&*e, state.a, none, mut ok, ExerciseSourceCache) else {
        cl.Close(e)
        return
    }
    cl.Close(e)
    state.ok = ok && leak.leaked_blocks == 0 && leak.leaked_bytes == 0 && e.LiveReservations() == before
}

test "Cached source survives a script and module hit with implicit constructors" (sys: &System) {
    var state := SourceCacheState(a: sys.arena, ok: false)
    Run[mut SourceCacheState](sys.arena, sys.io, Options.Default(), mut state, RunSourceCache).Must()
    Assert(state.ok)
}
