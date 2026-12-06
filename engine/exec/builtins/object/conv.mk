// Why: Provide shared Clause 7 conversion adapters, UTF-8/WTF-8 string helpers, wrapper-slot accessors, and a GC-rooted string builder for all builtin families.
// What: `InstanceTypeOf`, `ToNumber`, `FlatSpanOf`, `ScalarPrefix`, `IntegerOrInfinity`, `Int32Of`, `Uint32Of`, `AtomString`, `NewString`, `ToPropertyKey`, `IndexString`, `RequireObjectCoercible`, `OffPrimitiveData`, `PrimitiveData`, and `StrBuilder` (`New`, `Push`, `PushByte`, `Finish`, `Close`).
// How: Adapts `runtime` conversions and `oct_object.string` operations while keeping `StrBuilder`'s intermediate rope word rooted on `Env.root_scope` via `ValueRoot`.

import oct_base.bits
import oct_heap.word
import oct_object.exotic
import oct_object.prop
import oct_object.string
import oct_object.value
import runtime
import std.math
import stdrt = std.runtime

/// The instance type of object `obj`: one shape read.
export InstanceTypeOf(env: mut runtime.Env, obj: u32): u16 {
    var h := runtime.HeapOf(mut *env.s)
    return env.ss.GetShape(h.ShapeId(obj)).instance_type
}

// ECMA-262 7.1.4 ToNumber (sec-tonumber)
/// runtime.ToNumber(v) as an f64, or none with `cx.pending` set.
export ToNumber(env: mut runtime.Env, v: word.Value): ?f64 {
    n := runtime.ToNumber(env, v)
    if word.IsSentinel(n) {
        return none
    }
    return some(value.NumberValue(n))
}

/// The span of string `s`'s bytes, flattened first: none with an internal error pending when the flattening
/// runs out of memory. The caller reads the bytes with `env.s.Cells().SpanBytes` before it allocates again.
export FlatSpanOf(env: mut runtime.Env, s: u32): ?string.Span {
    flat := env.s.Flatten(s) else {
        _ = runtime.InternalIn(env)
        return none
    }
    span := env.s.Cells().SpanOf(flat) else {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(span)
}

/// The longest prefix of WTF-8 bytes `b` before its first lone surrogate (ED A0..BF), as a `str`: the scans of
/// `parseInt` and `parseFloat` stop at a surrogate, so they see this prefix and nothing past it.
export ScalarPrefix(b: []u8): str from b {
    var end := b.Len()
    for i in 0..b.Len() {
        if b[i] == 0xED && i + 1 < b.Len() && b[i + 1] >= 0xA0 {
            end = i
            break
        }
    }
    // INVARIANT wtf8-prefix: WTF-8 without surrogates is UTF-8, and the cut falls on a sequence's first byte.
    return str.From(b[0..end]) else { "" }
}

// ECMA-262 7.1.5 ToIntegerOrInfinity (sec-tointegerorinfinity)
/// ToIntegerOrInfinity's steps 2 to 6 over a Number already converted.
export IntegerOrInfinity(n: f64): f64 {
    // 2. If number is one of NaN, +0, -0, return 0. 3. If number is +inf or -inf, return number.
    if math.IsNan(n) || n == 0.0 {
        return 0.0
    }
    if math.IsInf(n) {
        return n
    }
    // 4. Let integer be floor(abs(number)). 5. If number < 0, set integer to -integer. 6. Return integer: a
    // truncation to zero is the mathematical 0, so +0.
    t := math.RoundToZero(n)
    return if t == 0.0 { 0.0 } else { t }
}

// ECMA-262 7.1.8 ToInt32 (sec-toint32)
/// ToInt32 over a Number already converted (steps 2 to 5): the integer modulo 2^32, as a signed value.
export Int32Of(n: f64): i32 {
    return bits.U32AsI32(Uint32Of(n))
}

// ECMA-262 7.1.9 ToUint32 (sec-touint32)
/// ToUint32 over a Number already converted (steps 2 to 5).
export Uint32Of(n: f64): u32 {
    // 2. If number is not finite or number is either +0 or -0, return +0.
    if !math.IsFinite(n) || n == 0.0 {
        return 0
    }
    // 3. Let int be truncate(R(number)). 4. Let int32bit be int modulo 2^32 (fmod is exact). 5. Return int32bit.
    var m := math.Mod(math.RoundToZero(n), TwoPow32)
    if m < 0.0 {
        m = m + TwoPow32
    }
    return Cast[u32](m)
}

const TwoPow32: f64 = 4294967296.0

/// The String of atom `name` (interned: a second call allocates nothing), or a sentinel.
export AtomString(env: mut runtime.Env, name: str): word.Value {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeStringUnchecked(atom)
}

/// A new flat String of WTF-8 bytes `b`, or a sentinel (out of memory).
export NewString(env: mut runtime.Env, b: []u8): word.Value {
    s := env.s.NewFlat(b) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeStringUnchecked(s)
}

// ECMA-262 7.1.21 ToPropertyKey (sec-topropertykey)
/// runtime.ToPropertyKey(v) as a storage key (an index or a named key), or none with `cx.pending` set.
export ToPropertyKey(env: mut runtime.Env, v: word.Value): ?prop.PropertyKey {
    var key := runtime.ToPropertyKey(env, v)
    if word.IsSentinel(key) {
        return none
    }
    if word.IsBigInt(key) {
        // ECMA-262 7.1.19 step 3: BigInt converts to its decimal String representation.
        key = runtime.ToString(env, key)
        if word.IsSentinel(key) {
            return none
        }
    }
    k := (prop.ToPropertyKey(mut *env.s, env.atoms, key) else {
        _ = runtime.InternalIn(env)
        return none
    }) else {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(k)
}

/// The String of array index `i`, interned.
export IndexString(env: mut runtime.Env, i: u32): word.Value {
    var buf: [10]u8 = [0; 10]
    var n := 10
    var x := i
    for {
        n -= 1
        buf[n] = 0x30 + Trunc[u8](x % 10)
        x = x / 10
        if x == 0 {
            break
        }
    }
    atom := env.s.InternBytes(env.atoms, buf[n..10]) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeStringUnchecked(atom)
}

// ECMA-262 7.2.1 RequireObjectCoercible (sec-requireobjectcoercible)
/// `v` itself, or EXC with a TypeError pending for `undefined` and `null`.
export RequireObjectCoercible(env: mut runtime.Env, v: word.Value): word.Value {
    // 1. If argument is either undefined or null, throw a TypeError exception. 2. Return unused.
    if word.IsUndefinedOrNull(v) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "cannot convert undefined or null to object")
    }
    return v
}

/// The byte offset of a wrapper's one internal word, its [[XData]] (from the wrapper instance-type layout).
export const OffPrimitiveData: u64 = exotic.OffStringData

/// The [[XData]] of object `obj` when it is a wrapper of instance type `t`, else none (thisNumberValue and the rest).
export PrimitiveData(env: mut runtime.Env, obj: u32, t: u16): ?word.Value {
    if InstanceTypeOf(env, obj) != t {
        return none
    }
    var h := runtime.HeapOf(mut *env.s)
    return some(h.LoadValue(obj, OffPrimitiveData + 8, OffPrimitiveData))
}

/// The bytes a builder holds before it makes a string of them: a stack chunk, so a short result allocates once.
const BuilderChunk: int = 4096

/// A String built from WTF-8 pieces without an arena: pieces fill a stack chunk, and a full chunk becomes a flat
/// string concatenated to what came before (forming a balanced rope). The accumulated rope word is GC-rooted via
/// `Env.root_scope` (`ValueRoot`) so moving nursery collections during flushes relocate it soundly.
export linear mut view struct StrBuilder {
    buf: [BuilderChunk]u8
    n: int
    acc: ValueRoot
}

/// An empty builder rooted on `rs_opt` (`env.root_scope`).
export StrBuilder.New(rs_opt: ?&stdrt.RootScope): StrBuilder from rs_opt {
    return StrBuilder(buf: [0; BuilderChunk], n: 0, acc: ValueRoot.Push(rs_opt, word.Undefined))
}

/// Appends `b` (whole WTF-8 sequences, at most BuilderChunk bytes): false with an internal error pending when a
/// flush runs out of memory.
export StrBuilder.Push(mut self, env: mut runtime.Env, b: []u8): bool {
    if self.n + b.Len() > BuilderChunk && !self.Flush(env) {
        return false
    }
    for i in 0..b.Len() {
        self.buf[self.n + i] = b[i]
    }
    self.n += b.Len()
    return true
}

/// Appends one byte (an ASCII character).
export StrBuilder.PushByte(mut self, env: mut runtime.Env, c: u8): bool {
    if self.n == BuilderChunk && !self.Flush(env) {
        return false
    }
    self.buf[self.n] = c
    self.n += 1
    return true
}

/// Makes a string of the chunk and joins it to the rooted accumulator.
StrBuilder.Flush(mut self, env: mut runtime.Env): bool {
    piece := env.s.NewFlat(self.buf[0..self.n]) else {
        _ = runtime.InternalIn(env)
        return false
    }
    self.n = 0
    prev := self.acc.Load()
    if word.IsString(prev) {
        r_piece := ValueRoot.Push(env.root_scope, word.EncodeStringUnchecked(piece))
        defer r_piece.Pop()
        joined := env.s.Concat(word.RefIndex(self.acc.Load()), word.RefIndex(r_piece.Load())) else {
            _ = runtime.InternalIn(env)
            return false
        }
        self.acc.Store(word.EncodeStringUnchecked(joined))
    } else {
        self.acc.Store(word.EncodeStringUnchecked(piece))
    }
    return true
}

/// The built String, or a sentinel. Call `Close` (via `defer out.Close()`) to pop the root.
export StrBuilder.Finish(mut self, env: mut runtime.Env): word.Value {
    if self.n > 0 || !word.IsString(self.acc.Load()) {
        if !self.Flush(env) {
            return word.Exc
        }
    }
    res := self.acc.Load()
    if !word.IsString(res) {
        return runtime.InternalIn(env)
    }
    return res
}

/// Pops the builder's `ValueRoot` from `Env.root_scope`.
export StrBuilder.Close(self) {
    StrBuilder(buf: _, n: _, acc: r) := self
    r.Pop()
}
