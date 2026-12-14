// Why: Hosts need UTF-8 output without constructing an intermediate JS string.
// What: StringifyJsonUtf8To and its non-collecting fast traversal.
// How: Stage bytes privately, then append to the caller's list only after serialization succeeds.

import oct_heap.word
import runtime

// Direct-to-wire `JSON.stringify` UTF-8 entry: streams straight into caller-owned `out: mut List[u8]`
// with zero Halo JS `String` or heap allocations on the `JsonCleanShapeMeta` fast path, falling back to full
// ECMA-262 25.5.4 semantics on `toJSON`, getters, Proxies, BigInts, or circular graphs.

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
    protos: &FastProtos,
    val0: word.Value,
): FastOutcome {
    use_persist := pcache.Prepare(realm_id, subspace, protos.obj_proto_obj, pub_epoch)
    if use_persist {
        protos.Remember(pcache)
    }
    var fast := NewFastState(aux, *protos, pcache, use_persist, 0, 0)
    return FastSerializeTop(rc, out, mut fast, val0)
}

/// Direct-to-wire `JSON.stringify(val)` writing RFC 8259 UTF-8 JSON bytes into `out`.
/// On the fast path (`JsonCleanShapeMeta`, plain primitives/arrays/clean objects), allocates ZERO Halo JS strings
/// or heap cells and writes straight into caller-owned `out` without staging-buffer copies. On slow path (`toJSON`,
/// Proxy, getters, BigInt, cycles), runs full ECMA-262 25.5.4 semantics.
/// Returns `word.True` (serialized into `out`), `word.Undefined` (top-level omitted, `out` untouched), or
/// `word.Exc`/`word.Term` (error pending or terminated, `out` untouched).
export StringifyJsonUtf8To(env: mut runtime.Env, val: word.Value, out: mut List[u8]): OutOfMemory!word.Value {
    hi0 := Trunc[u32](val >> 32)
    if val == word.Undefined || hi0 == word.HiSymbol {
        return word.Undefined
    }
    orig_len := out.Len()
    var out_sc := env.scratch.Sub() else {
        fail OutOfMemory
    }
    defer out_sc.Free()
    protos := CheckProtosClean(&*env)
    init_cap := EstimateStringifyCap(&*env, val)
    try out.Resize(orig_len + init_cap, 0)
    var jbuf := NewSliceBuf(&out_sc, mut out.ItemsMut()[orig_len..orig_len + init_cap])
    var rc := FastReadCtx(c: env.s.c, bt: &*env.s.bt, agent_cx: &*env.s.agent_cx, ss: env.ss, pk: env.pk)
    outcome := RunFastTopWire(
        &rc,
        mut env.jobs.json_stringify_cache,
        env.realm.Id(),
        env.realm.Subspace(),
        env.cycle.PublicShapeEpoch(),
        &out_sc,
        mut jbuf,
        &protos,
        val,
    )
    if outcome == FastOutcome.Ok {
        written := jbuf.Len()
        env.jobs.json_stringify_cache.RecordOutLen(written)
        if !jbuf.grew {
            out.Truncate(orig_len + written)
            return word.True
        }
        snap := try out_sc.Slice[u8](written)
        (mut snap[..]).CopyFrom(jbuf.Slice())
        out.Truncate(orig_len)
        try out.Extend(snap[..])
        return word.True
    }
    if outcome != FastOutcome.Bail {
        out.Truncate(orig_len)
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
        fail OutOfMemory
    }
    // Slow path fallback (`toJSON`, getters, Proxy, BigInt, custom prototypes, dictionary shapes, etc.).
    jbuf.Clear()
    jbuf.ascii = true
    t := runtime.ReserveTopWith(env, &[word.Undefined, word.Undefined, word.Undefined, val]) else {
        out.Truncate(orig_len)
        return word.Exc
    }
    defer runtime.Release(env, t)
    fp := env.s.agent_cx.lumen_fp
    r := StringifySlowInto(env, fp, &t, false, false, mut jbuf, protos, 1, false)
    if r == word.True {
        written := jbuf.Len()
        if !jbuf.grew {
            out.Truncate(orig_len + written)
            return word.True
        }
        snap := try out_sc.Slice[u8](written)
        (mut snap[..]).CopyFrom(jbuf.Slice())
        out.Truncate(orig_len)
        try out.Extend(snap[..])
        return word.True
    }
    out.Truncate(orig_len)
    return r
}
