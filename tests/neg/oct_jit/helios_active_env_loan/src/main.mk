import oct_exec.runtime
import oct_heap.trusted
import oct_jit.rt

/// The pending owner prevents the original runtime from changing its current Realm or re-entering.
export SwitchWhilePending(a: &Arena, env: mut runtime.Env, function: u32, image: trusted.ImageRef) {
    owner := rt.StageActiveHeliosRealmDep(a, mut *env, function, image) else { return }
    env.s.agent_cx.realm = 0
    _ = owner.Close(0)
}
