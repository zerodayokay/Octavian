// Why: Provide GC-rooting primitives (`ValueRoot`, `TopTemps`, `KeyWord`, `KeyOfWord`, `KeyIn`) for builtins holding JS values or property keys across allocations.
// What: `ValueRoot` (`Push`, `Load`, `Store`, `Pop`), `TopTemps`, `KeyWord`, `KeyOfWord`, and `KeyIn`.
// How: `ValueRoot` roots onto `Env.root_scope` (with a local fallback when `root_scope` is `none`), and `KeyWord` encodes `PropertyKey` as a `word.Value` so fresh atoms stay rooted in frame temporaries.

import oct_base.bits
import oct_heap.word
import oct_object.prop
import oct_object.value
import runtime
import stdrt = std.runtime

/// Linear handle rooting a JS `word.Value` on `Env.root_scope` when installed (always true in engine runs).
export linear mut view struct ValueRoot {
    root: ?stdrt.Root[word.Value]
    fallback: word.Value
}

/// Pushes `v` onto `rs_opt` (or stores it in `fallback` when `rs_opt` is `none`).
export ValueRoot.Push(rs_opt: ?&stdrt.RootScope, v: word.Value): ValueRoot from rs_opt {
    if rs := rs_opt {
        return ValueRoot(root: some(rs.Push(v)), fallback: word.Undefined)
    }
    return ValueRoot(root: none, fallback: v)
}

/// Reads the live (post-GC-relocation) `word.Value`.
export ValueRoot.Load(&self): word.Value {
    if r := &self.root {
        return r.Get()
    }
    return self.fallback
}

/// Updates the rooted `word.Value`.
export ValueRoot.Store(mut self, v: word.Value) {
    if r := &self.root {
        r.Set(v)
        return
    }
    self.fallback = v
}

/// Pops the root from `RootScope`.
export ValueRoot.Pop(self) {
    ValueRoot(root: opt, fallback: _) := self
    if r := opt {
        r.Pop()
    }
}

/// `n` temporaries in the frame on top, for an exported helper that other families call with values and no frame:
/// it runs inside a native, whose frame PushFrame made `lumen_fp`. Reserve refuses any other frame, with an
/// internal error pending.
export TopTemps(env: mut runtime.Env, n: u64): ?runtime.Temps {
    return runtime.Reserve(env, env.s.agent_cx.lumen_fp, 0, n)
}

/// Storage key `key` as the value word a temporary roots: an index as its Number, a name as its atom's String or its
/// Symbol (PropKey's word).
export KeyWord(key: prop.PropertyKey): word.Value {
    return match key {
        prop.PropertyKey.Index(i) { IndexWord(i) }
        prop.PropertyKey.Named(k) { k.word }
    }
}

/// The storage key of `w`, a word KeyWord made: no lookup, no allocation.
export KeyOfWord(env: &runtime.Env, w: word.Value): prop.PropertyKey {
    cl := env.s.Cells()
    if word.IsSymbol(w) {
        return prop.PropertyKey.Named(k: prop.SymbolPropertyKey(cl, word.RefIndex(w)))
    }
    if word.IsString(w) {
        return prop.AtomPropertyKey(cl, word.RefIndex(w))
    }
    // An index: KeyWord made it a Number in [0, 2^32 - 2] (IndexWord).
    return prop.PropertyKey.Index(i: bits.ToUint32(value.NumberValue(w)))
}

/// The storage key rooted in temporary `at` of `t` (KeyWord).
export KeyIn(env: &runtime.Env, t: &runtime.Temps, at: u64): prop.PropertyKey {
    return KeyOfWord(env, t.Load(&*env.vs, at))
}
