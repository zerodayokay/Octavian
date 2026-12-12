// Why: Small builtin calls spend much of their time entering a new native frame.
// What: Direct one-argument calls for array push, String conversion and collection methods.
// How: Check the callee and receiver before any side effect. A mismatch runs runtime.Call
// at the same safepoint. Only String conversion allocates on the direct path.

import helios_x64
import oct_exec.builtins.array
import oct_exec.builtins.table
import builtin_string = oct_exec.builtins.string
import oct_exec.runtime
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.shape

/// The call a direct builtin leaf runs (`callee`, `this`, `arg0` as the Helios call stage passed them).
struct HeliosBuiltinDirectArg {
    callee: u64
    this_val: u64
    arg0: u64
}

// `Array.prototype.push(v)` on a fast array with room for one more element: the element stored in place (through the
// write barrier), then the store length and the array's `length` (ECMA-262 23.1.3.23 steps 5 to 7 for one item), and
// the new length returned; none (nothing changed) for any other receiver, a full store or a length past 2^32 - 2.
TryBuiltinPushDirect(env: mut runtime.Env, this_val: u64, v: u64): ?word.Value {
    arr := array.FastArray(env, this_val) else {
        return none
    }
    if !array.ProtosElementFree(env, arr) {
        return none
    }
    len := array.ArrayLen(env, arr)
    if u64(len) +% 1 > array.MaxIndex +% 1 {
        return none
    }
    var h := runtime.HeapOf(mut *env.s)
    sv := elements.ReadStore(&h, arr)
    if sv.idx == 0 || u64(sv.start) +% u64(len) >= u64(sv.cap) {
        return none
    }
    grow := elements.SetElementInPlace(mut h, arr, len, v) else {
        return some(runtime.InternalIn(env))
    }
    if g := grow {
        // A kind change whose layout differs needs a new store: the full call makes it (nothing was changed).
        _ = g
        return none
    }
    if !elements.SetArrayLengthField(mut h, arr, len +% 1) {
        return some(runtime.InternalIn(env))
    }
    return some(array.Num(u64(len) +% 1))
}

// `String(v)` for a Number or a String `v` (ECMA-262 22.1.1.1 steps 2 and 4: ToString(v), returned as is when no
// NewTarget); none for any other value.
TryBuiltinStringDirect(env: mut runtime.Env, v: u64): ?word.Value {
    if word.IsString(v) {
        return some(v)
    }
    if word.IsInt32(v) || word.IsDouble(v) {
        return some(runtime.ToString(env, v))
    }
    return none
}

// Identify the function actually called. The prototype where it was loaded
// is only a lowering hint and can be overwritten before this point.
BuiltinIndex(env: &runtime.Env, callee: word.Value): ?u32 {
    if !word.IsObject(callee) {
        return none
    }
    fn_cell := word.RefIndex(callee)
    fr := env.s.bt.ReadCell(env.s.c, fn_cell, closure.OffCaptureCount) else {
        return none
    }
    fn_rec := env.ss.GetShape(fr.U32(cage.OffShapeId))
    t := fn_rec.instance_type
    // No realm test: neither fast path depends on the callee's realm (push stores into its receiver, String makes a
    // string, which belongs to no realm), and a builtin function's shape may be a public one (subspace 0) in any realm.
    if !cell.IsFunctionType(t) || t == cell.InstanceClassConstructor || t == cell.InstanceBoundFunction || (fn_rec.flags & shape.ShapeFlagCallable) == 0 {
        return none
    }
    fn_index := fr.U32(closure.OffFunctionIndex)
    entry := env.code.GetFunction(fn_index) else {
        return none
    }
    if entry.Kind() != trusted.CodeKindNative {
        return none
    }
    return some(fn_index)
}

// A miss leaves the stage untouched so the ordinary call can retry safely.
TryHeliosBuiltinDirectWords(env: mut runtime.Env, callee: u64, this_val: u64, arg0: u64): ?word.Value {
    fn_index := BuiltinIndex(&*env, callee) else { return none }
    nat := env.natives.Lookup(fn_index) else {
        return none
    }
    nat_addr := EntBodyAddr(&nat)
    push_fn: runtime.NativeFn = array.ArrayPush
    if nat_addr == EntBodyAddr(&push_fn) {
        return TryBuiltinPushDirect(env, this_val, arg0)
    }
    string_fn: runtime.NativeFn = builtin_string.StringConstructor
    if nat_addr == EntBodyAddr(&string_fn) {
        return TryBuiltinStringDirect(env, arg0)
    }
    ordinal := env.natives.OrdinalOf(fn_index) else { return none }
    return table.CollectionLeaf(env, ordinal, this_val, 1, arg0, word.Undefined)
}

// The leaf's body on the dispatched `env`: the fast path, else the full call. The fast path's only allocation is the
// String result it returns, so `a`'s words are still the values the stage passed whenever the full call runs.
HeliosBuiltinDirectIn(env: mut runtime.Env, a: HeliosBuiltinDirectArg): u64 {
    if fast := TryHeliosBuiltinDirectWords(env, a.callee, a.this_val, a.arg0) {
        env.jobs.builtin_direct_calls = env.jobs.builtin_direct_calls +% 1
        return fast
    }
    arg0_fb: [1]word.Value = [a.arg0]
    return runtime.Call(env, a.callee, a.this_val, &arg0_fb)
}

// Direct C-ABI leaf for `HeliosClusterBuiltinDirect(cx, callee, this_val, arg0)`.
HeliosLeafBuiltinDirect(cx_addr: uint, callee: u64, this_val: u64, arg0: u64): u64 {
    arg := HeliosBuiltinDirectArg(callee: callee, this_val: this_val, arg0: arg0)
    return EntDispatchEnv[HeliosBuiltinDirectArg](cx_addr, arg, HeliosBuiltinDirectIn)
}

// `String(int32)`: Helios O2 calls this leaf only behind the site's `CheckFunction(%String%)` and an
// Int32 tag test on `arg0` (low_builtin.mk `LowEmitStringCall`), so it formats and runs no script: the agent's cached
// atom for 0..1023, else one flat string of the digits (`runtime.Int32ToString`). It may collect (the result
// allocation) and throw (out of memory). Any other `arg0` is a lowering bug, answered with the internal error.
HeliosInt32StringIn(env: mut runtime.Env, arg0: u64): u64 {
    if !word.IsInt32(arg0) {
        return runtime.InternalIn(env)
    }
    env.jobs.int32_string_calls = env.jobs.int32_string_calls +% 1
    return runtime.Int32ToString(env, word.UnboxInt32(arg0))
}

// Direct C-ABI leaf for `HeliosClusterInt32String(cx, callee, this_val, arg0)`: only `arg0` is read,
// so the dispatch carries that one word.
HeliosLeafInt32String(cx_addr: uint, callee: u64, this_val: u64, arg0: u64): u64 {
    _ = callee
    _ = this_val
    return EntDispatchEnv[u64](cx_addr, arg0, HeliosInt32StringIn)
}

// The address of the direct builtin leaf cluster helper `id` (`HeliosClusterHelperAddr`'s builtin rows), or 0.
HeliosBuiltinLeafAddr(id: u32): u64 {
    if id == helios_x64.HeliosClusterBuiltinDirect {
        f: HeliosLeafMegaSetFn = HeliosLeafBuiltinDirect
        return EntBodyAddr(&f)
    }
    if id == helios_x64.HeliosClusterInt32String {
        f: HeliosLeafMegaSetFn = HeliosLeafInt32String
        return EntBodyAddr(&f)
    }
    return 0
}
