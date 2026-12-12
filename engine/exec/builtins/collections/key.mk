// Why: Implements key canonicalization (`-0` to `+0`), stable keyed hashing, and `SameValueZero` equality for `Map` and `Set`.
// What: `CanonicalizeKeyedCollectionKey`, `SameValueZero`, `PrepareKey`, `NextIdentityHash`, `ObjectIdentityHash`, `HashBigInt`, `BigIntEqual`.
// How: Flattens ropes during key preparation, hashes objects via lazily assigned per-object identity hashes from the agent's PRNG, hashes numbers/BigInts/symbols deterministically without using the cluster secret, and performs allocation-free `SameValueZero` comparisons.

import oct_base.hash
import oct_heap.cage
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.symbol
import oct_object.value
import runtime

// ECMA-262 24.5.1 CanonicalizeKeyedCollectionKey (sec-canonicalizekeyedcollectionkey)
/// Canonicalizes `-0` to `+0` (and NaN/Int32-range numbers to their canonical forms).
export CanonicalizeKeyedCollectionKey(key: word.Value): word.Value {
    // 1. If key is -0𝔽, return +0𝔽. 2. Return key.
    if word.IsDouble(key) {
        d := word.UnboxDouble(key)
        if d == 0.0 {
            return word.BoxInt32(0)
        }
        if d != d {
            return word.CanonicalNaN
        }
        return value.FromNumber(d)
    }
    return key
}

/// Canonicalizes the key in temporary `key_slot` of `t`, flattens String ropes if needed, and returns its 32-bit
/// cluster-keyed hash; stores the canonical/flattened key back into `key_slot`. None with a fault pending on OOM.
PrepareKey(env: mut runtime.Env, t: &runtime.Temps, key_slot: u64): ?u32 {
    k := CanonicalizeKeyedCollectionKey(t.Load(&*env.vs, key_slot))
    t.Store(mut *env.vs, key_slot, k)
    if word.IsString(k) {
        res := env.s.Flattened(word.RefIndex(k)) else {
            _ = runtime.InternalIn(env)
            return none
        }
        t.Store(mut *env.vs, key_slot, word.EncodeStringUnchecked(res.idx))
        info := env.s.HashOf(res.idx) else {
            _ = runtime.InternalIn(env)
            return none
        }
        return some(info.Key(env.s.secret))
    }
    if word.IsObject(k) {
        return ObjectIdentityHash(env, t, key_slot)
    }
    return some(PrimitiveHash(&*env, k))
}

// The caller has canonicalized numbers and excluded objects and strings.
PrimitiveHash(env: &runtime.Env, k: word.Value): u32 {
    if word.IsNumber(k) {
        return hash.MixF64(value.NumberValue(k), env.s.secret)
    }
    if word.IsSymbol(k) {
        return symbol.KeyHash(env.s.Cells(), word.RefIndex(k))
    }
    if word.IsBigInt(k) {
        return HashBigInt(env, word.RefIndex(k))
    }
    return hash.MixU64(k, env.s.secret)
}

/// Draws the next 32-bit non-zero identity hash from the agent's object-state record.
NextIdentityHash(env: mut runtime.Env): u32 {
    if env.s.state.HashSeed() == 0 {
        init := hash.IdentityHashState.New(u64(env.realm.AgentId()), env.s.secret)
        env.s.state.SetHashSeed(init.seed)
        env.s.state.SetHashCounter(init.counter)
    }
    var st := hash.IdentityHashState(seed: env.s.state.HashSeed(), counter: env.s.state.HashCounter())
    h := hash.NextIdentityHash(mut st, env.s.secret)
    env.s.state.SetHashCounter(st.counter)
    return h
}

/// Public objects without an overflow store use their existing stable identity.
PublicObjectHash(env: &runtime.Env, obj_idx: u32): u32 {
    h16 := env.s.bt.CellLoadAux16(env.s.c, obj_idx, cage.ObjectHeaderBytes)
    return hash.MixU32(if h16 != 0 { u32(h16) } else { obj_idx }, env.s.secret)
}

/// Inserting a private object always installs a non-zero hash in its overflow
/// store. Without one it cannot be present, even if the object has properties.
/// A miss must not allocate storage on a key which may outlive the collection.
ExistingIdentityHash(env: &runtime.Env, obj_idx: u32): ?u32 {
    ov := env.s.bt.CellLoadRef32(env.s.c, obj_idx, cage.ObjectHeaderBytes, cage.OffOverflow)
    if ov != 0 {
        existing := env.s.bt.CellLoadRef32(env.s.c, ov, cell.OverflowHeaderBytes, cell.OffOverflowHash)
        return if existing != 0 { some(existing) } else { none }
    }
    if (env.s.bt.CellLoadGc(env.s.c, obj_idx, cage.ObjectHeaderBytes) & cage.GcPublic) != 0 {
        return some(PublicObjectHash(env, obj_idx))
    }
    return none
}

/// Distinguish a never-inserted object (no hash, successful miss) from
/// allocation failure while flattening a string key (no hash, fault pending).
LookupKeyHash(env: mut runtime.Env, t: &runtime.Temps, key_slot: u64): (key_hash: ?u32, ok: bool) {
    key := t.Load(&*env.vs, key_slot)
    if word.IsObject(key) {
        return (key_hash: ExistingIdentityHash(&*env, word.RefIndex(key)), ok: true)
    }
    key_hash := PrepareKey(env, t, key_slot)
    return (key_hash: key_hash, ok: key_hash.IsSome())
}

/// Returns the stable 32-bit identity hash of the Object in `obj_slot` of `t`.
ObjectIdentityHash(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64): ?u32 {
    obj_idx := word.RefIndex(t.Load(&*env.vs, obj_slot))
    gc := env.s.bt.CellLoadGc(env.s.c, obj_idx, cage.ObjectHeaderBytes)
    ov := env.s.bt.CellLoadRef32(env.s.c, obj_idx, cage.ObjectHeaderBytes, cage.OffOverflow)
    if ov != 0 {
        existing := env.s.bt.CellLoadRef32(env.s.c, ov, cell.OverflowHeaderBytes, cell.OffOverflowHash)
        if existing != 0 {
            return some(existing)
        }
        cand := NextIdentityHash(env)
        cur_idx := word.RefIndex(t.Load(&*env.vs, obj_slot))
        cur_ov := env.s.bt.CellLoadRef32(env.s.c, cur_idx, cage.ObjectHeaderBytes, cage.OffOverflow)
        var h32 := cand
        if (gc & cage.GcPublic) != 0 {
            cas := env.s.bt.CellCasU32(env.s.c, cur_ov, cell.OverflowHeaderBytes, cell.OffOverflowHash, 0, cand)
            h32 = if cas.ok { cand } else { cas.value }
        } else {
            _ = env.s.bt.CellStoreRef32(env.s.c, cur_ov, cell.OverflowHeaderBytes, cell.OffOverflowHash, cand)
        }
        _ = env.s.bt.CellCasAux16(env.s.c, cur_idx, cage.ObjectHeaderBytes, 0, Trunc[u16](h32))
        return some(h32)
    }
    if (gc & cage.GcPublic) != 0 {
        return some(PublicObjectHash(&*env, obj_idx))
    }
    h32 := NextIdentityHash(env)
    var h := runtime.HeapOf(mut *env.s)
    new_ov := h.Alloc(cell.OverflowHeaderBytes, cell.InternalShapeOverflowStore, 0) else {
        _ = runtime.InternalIn(env)
        return none
    }
    _ = h.StoreRaw32(new_ov, cell.OverflowHeaderBytes, cell.OffOverflowHash, h32)
    _ = h.StoreRaw32(new_ov, cell.OverflowHeaderBytes, cell.OffOverflowCap, 0)
    if !h.StoreRef32(word.RefIndex(t.Load(&*env.vs, obj_slot)), cage.ObjectHeaderBytes, cage.OffOverflow, new_ov) {
        _ = runtime.InternalIn(env)
        return none
    }
    _ = env.s.bt.CellCasAux16(env.s.c, word.RefIndex(t.Load(&*env.vs, obj_slot)), cage.ObjectHeaderBytes, 0, Trunc[u16](h32))
    return some(h32)
}

/// Computes a 32-bit keyed hash of BigInt cell `idx`.
HashBigInt(env: &runtime.Env, idx: u32): u32 {
    cl := bigint.Cells(c: env.s.c, bt: &*env.s.bt)
    n := cl.LimbCount(idx)
    sign: u64 = if cl.IsNegative(idx) { 1 } else { 0 }
    var acc := hash.MixU64(sign | (n << 1), env.s.secret)
    var i: u64 = 0
    for i < n {
        acc = hash.MixU64(u64(acc) ^ cl.Limb(idx, n, i), env.s.secret)
        i = i +% 1
    }
    return acc
}

/// True when BigInt cells `a` and `b` represent the same mathematical integer.
BigIntEqual(env: &runtime.Env, a: u32, b: u32): bool {
    if a == b {
        return true
    }
    cl := bigint.Cells(c: env.s.c, bt: &*env.s.bt)
    if cl.IsNegative(a) != cl.IsNegative(b) {
        return false
    }
    n := cl.LimbCount(a)
    if cl.LimbCount(b) != n {
        return false
    }
    var i: u64 = 0
    for i < n {
        if cl.Limb(a, n, i) != cl.Limb(b, n, i) {
            return false
        }
        i = i +% 1
    }
    return true
}

// ECMA-262 7.2.10 SameValueZero (sec-samevaluezero)
/// SameValueZero(a, b) for prepared keys (Strings already flattened/resolved): allocation-free.
export SameValueZero(env: &runtime.Env, a: word.Value, b: word.Value): bool {
    // 1. If Type(x) is Number, return Number::sameValueZero(x, y).
    if a == b {
        return true
    }
    if word.IsNumber(a) && word.IsNumber(b) {
        return value.SameNumberValueZero(a, b)
    }
    // 2. Return SameValueNonNumber(x, y).
    if word.IsString(a) && word.IsString(b) {
        cl := env.s.Cells()
        sa := cl.SpanOf(word.RefIndex(a)) else {
            return false
        }
        sb := cl.SpanOf(word.RefIndex(b)) else {
            return false
        }
        return cl.SpansEqual(sa, sb)
    }
    if word.IsBigInt(a) && word.IsBigInt(b) {
        return BigIntEqual(env, word.RefIndex(a), word.RefIndex(b))
    }
    return false
}
