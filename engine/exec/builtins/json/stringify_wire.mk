// Why: Hosts need UTF-8 output without constructing an intermediate JS string.
// What: StringifyJsonUtf8To and its non-collecting fast traversal.
// How: Stage bytes privately, then append to the caller's list only after serialization succeeds.

import builtins.array
import oct_heap.word
import oct_object.string
import runtime

// Direct-to-wire `JSON.stringify` UTF-8 entry: streams straight into caller-owned `out: mut List[u8]`
// with zero Halo JS `String` or heap allocations on the `JsonCleanShapeMeta` fast path, falling back to full
// ECMA-262 25.5.4 semantics on `toJSON`, getters, Proxies, BigInts, or circular graphs.

// Non-allocating probe for `"toJSON"` in `env.atoms`; returns 0 if `"toJSON"` has never been interned.
FindToJsonAtom(env: &runtime.Env): u32 {
    b := "toJSON".AsBytes()
    info := string.InfoOfBytes(b, env.s.secret)
    key := info.Key(env.s.secret)
    p := string.BytesProbe(b)
    return env.atoms.Find(env.s.Cells(), &p, key) else { u32(0) }
}

// Statically non-allocating / non-collecting fast-path invocation (takes `&FastReadCtx`, never `mut runtime.Env`),
// so `val` stays CS38-valid across the fast-path attempt without pushing a VM stack frame on the hot path.
RunFastTopWire(
    rc: &FastReadCtx,
    pcache: mut runtime.JsonStringifyCache,
    realm_id: u32,
    subspace: u16,
    pub_epoch: u32,
    aux: &Arena,
    out: mut JsonBuf,
    protos: mut FastProtos,
    val0: word.Value,
): FastOutcome {
    use_persist := pcache.Prepare(realm_id, subspace, protos.obj_proto_obj, pub_epoch)
    var fast := NewFastState(aux, *protos, pcache, use_persist, 0, 0)
    outcome := FastSerializeTop(rc, out, mut fast, val0)
    *protos = fast.protos
    return outcome
}

/// Direct-to-wire `JSON.stringify(val)` writing RFC 8259 UTF-8 JSON bytes into `out`.
/// On the fast path (`JsonCleanShapeMeta`, plain primitives/arrays/clean objects), allocates ZERO Halo JS strings
/// or heap cells. On slow path (`toJSON`, Proxy, getters, BigInt, cycles), runs full ECMA-262 25.5.4 semantics.
/// Returns `word.True` (serialized into `out`), `word.Undefined` (top-level omitted, `out` untouched), or
/// `word.Exc`/`word.Term` (error pending or terminated, `out` untouched).
export StringifyJsonUtf8To(env: mut runtime.Env, val: word.Value, out: mut List[u8]): OutOfMemory!word.Value {
    var out_sc := env.scratch.Sub() else {
        fail OutOfMemory
    }
    defer out_sc.Free()
    var aux_sc := env.scratch.Sub() else {
        fail OutOfMemory
    }
    defer aux_sc.Free()
    var to_json_atom := FindToJsonAtom(&*env)
    var protos := CheckProtosClean(&*env, to_json_atom)
    init_cap := EstimateStringifyCap(&*env, val)
    var inline_buf: [InlineOutputBytes]u8 = [0; InlineOutputBytes]
    var jbuf := NewOutputBuf(&out_sc, mut inline_buf, init_cap)
    var rc := FastReadCtx(c: env.s.c, bt: &*env.s.bt, agent_cx: &*env.s.agent_cx, ss: env.ss, pk: env.pk)
    outcome := RunFastTopWire(
        &rc,
        mut env.jobs.json_stringify_cache,
        env.realm.Id(),
        env.realm.Subspace(),
        env.cycle.PublicShapeEpoch(),
        &aux_sc,
        mut jbuf,
        mut protos,
        val,
    )
    if outcome == FastOutcome.Ok {
        env.jobs.json_stringify_cache.RecordOutLen(jbuf.Len())
        try out.Extend(jbuf.Slice())
        return word.True
    }
    if outcome == FastOutcome.Omitted {
        return word.Undefined
    }
    if outcome == FastOutcome.Circular {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Converting circular structure to JSON")
    }
    if outcome == FastOutcome.RangeError {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded")
    }
    if outcome == FastOutcome.Term {
        return word.Term
    }
    if outcome == FastOutcome.Oom {
        fail OutOfMemory
    }
    // Slow path fallback (`toJSON`, getters, Proxy, BigInt, custom prototypes, dictionary shapes, etc.).
    jbuf.Clear()
    jbuf.ascii = true
    t := runtime.ReserveTopWith(env, &[word.Undefined, word.Undefined, word.Undefined, val]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    if to_json_atom == 0 {
        to_json_atom = array.Atom(env, "toJSON") else {
            return word.Exc
        }
        protos = CheckProtosClean(&*env, to_json_atom)
    }
    fp := env.s.agent_cx.lumen_fp
    r := StringifySlowInto(env, fp, &t, false, false, mut jbuf, protos, 1, false)
    if r == word.True {
        try out.Extend(jbuf.Slice())
    }
    return r
}
