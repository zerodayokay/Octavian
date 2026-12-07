import builtins.buffer
import oct_heap.word
import oct_object.string
import runtime

// W1D tests for structuredClone and transfer-list rejection on Wasm / DataStore-backed ArrayBuffers.

BodyWasmSerialize(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    store_idx := env.realm.AllocateSharedStore(env.s.c, env.s.tbl, 16, 16, 0) else {
        ck.That(false)
        return
    }
    ab := buffer.NewDataStoreArrayBuffer(env, store_idx, 16, 16, true, true)
    ck.That(buffer.IsArrayBufferObj(&*env, ab))
    ab_idx := word.RefIndex(ab)
    for bi in 0..16 {
        ck.That(buffer.WriteArrayBufferByte(&*env, ab_idx, Cast[u64](bi), Trunc[u8](0x30 + bi)))
    }

    // 1. structuredClone clones DataStore-backed ArrayBuffer bytes into a standard ArrayBuffer cleanly.
    ab_rt := RoundTrip(env, a, ab)
    ck.That(ab_rt != ab && buffer.IsArrayBufferObj(&*env, ab_rt))
    ck.That(!buffer.IsDetachedBuffer(&*env, word.RefIndex(ab_rt)))
    ck.That(buffer.ArrayBufferByteLength(&*env, word.RefIndex(ab_rt)) == 16)
    for bi in 0..16 {
        ck.That(buffer.ReadArrayBufferByte(&*env, word.RefIndex(ab_rt), Cast[u64](bi)) == Trunc[u8](0x30 + bi))
    }

    // 2. Transfer list rejects fixed-detach-key ArrayBuffer with DataCloneError and leaves buffer attached.
    xfer_arr := Arr(env, 1)
    _ = SetIdx(env, xfer_arr, 0, ab)
    bad := StructuredSerializeWithTransfer(env, a, ab, xfer_arr)
    ck.That(bad.IsNone())
    ck.That(env.s.agent_cx.pending != word.Undefined)
    env.s.agent_cx.pending = word.Undefined
    ck.That(!buffer.IsDetachedBuffer(&*env, word.RefIndex(ab)))
    ck.That(buffer.ReadArrayBufferByte(&*env, word.RefIndex(ab), 0) == 0x30)
}

test "W1D Serialize clones DataStore-backed ArrayBuffer and rejects fixed-detach-key transfer" (sys: &System) {
    Assert(try WithEnv(sys, BodyWasmSerialize))
}
