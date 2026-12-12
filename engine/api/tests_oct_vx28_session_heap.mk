// regression: a spawned agent's body keeps host state allocated from its cluster's process heap across its
// session polls (`SpawnAgentSession.Heap`, `SpawnAgentSession.PollShared`), and script signals that body through a
// per-agent embedder word a host function raises (`NativeSetEmbedderSlotInEnv`) without reaching any host state.

import oct_exec.agents
import oct_heap.word
import std.atomic
import std.time

const Vx28Word: u32 = 5
const Vx28Lowered: u64 = 0
const Vx28Raised: u64 = 1
const Vx28Rounds: int = 16
const Vx28RaiseArity: u32 = 0
const Vx28TimeoutSecs: i64 = 30

// What the agent body reports through `SetResult`.
const Vx28Ok: i32 = 1
const Vx28NotRaised: i32 = -1
const Vx28HeldWrong: i32 = -2
const Vx28SetupFailed: i32 = -3
const Vx28Stopped: i32 = -4

// Failure codes of the engine body.
const Vx28CodeCluster: u32 = 1
const Vx28CodeSpawn: u32 = 2
const Vx28CodeResult: u32 = 3
const Vx28CodeNoExit: u32 = 4

Vx28Raise(env: mut NativeEnv, fp: u64): word.Value {
    _ = fp
    _ = NativeSetEmbedderSlotInEnv(env, Vx28Word, Vx28Raised)
    return SyncUndefinedVal
}

// Polls through a shared borrow of the session while a list allocated from the session's heap lives, script raising
// the embedder word on every round.
Vx28Loop(w: mut Inside, sess: &SpawnAgentSession): i32 {
    heap := sess.Heap()
    alloc := heap.Alloc()
    var held := HeapList[u64].New(alloc)
    defer held.Free(alloc)
    fn_res := w.NewCapiHostFunction("raise", Vx28RaiseArity, false, Vx28Raise) else { return Vx28SetupFailed }
    w.SetGlobal("__vx28_raise", fn_res.val) else { return Vx28SetupFailed }
    for i in 0..Vx28Rounds {
        if sess.PollShared(&*w) {
            return Vx28Stopped
        }
        _ = w.SetEmbedderSlot(Vx28Word, Vx28Lowered)
        _ = w.Eval("vx28.js", "__vx28_raise()") else { return Vx28SetupFailed }
        if w.EmbedderSlot(Vx28Word) != Vx28Raised {
            return Vx28NotRaised
        }
        held.Push(alloc, Cast[u64](i)) else { return Vx28SetupFailed }
    }
    for i in 0..Vx28Rounds {
        if held.Items()[i] != Cast[u64](i) {
            return Vx28HeldWrong
        }
    }
    return Vx28Ok
}

Vx28Body(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    code := Vx28Loop(w, &*sess)
    sess.SetResult(word.BoxInt32(code))
}

BodyVx28(e: mut Engine, sc: &Scope, st: &MultiScaleState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else {
        st.code.Store(Vx28CodeCluster, atomic.Release)
        return
    }
    {
        ag := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), 0, Vx28Body) else {
            st.code.Store(Vx28CodeSpawn, atomic.Release)
            c.Close(e)
            return
        }
        defer ag.Close()
        var no_ex: ?AgentExitEntry = none
        ex_opt := ag.Wait(&*e, e.Io()) else { no_ex }
        if ex := ex_opt {
            if ex.exit.reason != agents.ExitReason.Returned || !OptI32Eq(DecodeIntWord(ex.result_word), Vx28Ok) {
                st.code.Store(Vx28CodeResult, atomic.Release)
            }
        } else {
            st.code.Store(Vx28CodeNoExit, atomic.Release)
        }
    }
    c.Close(e)
    if st.code.Load(atomic.Acquire) == 0 {
        st.ok.Store(1, atomic.Release)
    }
}

test "a spawned body keeps session-heap state across PollShared and sees script raise an embedder word" (sys: &System) {
    var st := MultiScaleState(a: sys.arena, ok: atomic.Atomic[u32].New(0), code: atomic.Atomic[u32].New(0))
    scope to := sys.io.Scope() {
        to.CancelAfter(time.Seconds(Vx28TimeoutSecs))
        RunWithHeap[&MultiScaleState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyVx28) else {}
    }
    if st.ok.Load(atomic.Acquire) != 1 {
        sys.PrintErr("code={c}\n", (c: st.code.Load(atomic.Acquire))) else {}
    }
    Assert(st.ok.Load(atomic.Acquire) == 1)
}
