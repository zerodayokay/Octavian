import builtins.array
import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.realm
import oct_object.shape
import oct_object.string
import runtime
import std.math

// JSON.parse's scanner and parser (ECMA-262 25.5.2, ECMA-404; 13 section 10; L1-77): copies the flattened input once
// into a scratch sub-arena slice for direct SIMD scanning (`parse_scan.mk`), caches repeated object keys in a 256-entry
// parser-local `KeyCache`, caches repeated object schemas in a 256-entry 2-way `ShapeTemplate` predictive matcher (skipping
// key scanning, hashing, interning, bloom-filtering, and shape-transition verification on repeated schemas), and allocates
// plain objects with sized inline slots (`4/8/16/32/64`, 0 overflow stores) in one `closure.NewObjectCell` call and packed
// arrays in one exact `NewLatticeStore` call.
// Rooting (13 1.2): a bounded VM-stack value buffer (`val_temps`) is reserved once per `ParseText` call;
// heap references (`IsReference`) are rooted in `val_temps` (tracked by a 64-bit `ref_mask`), while non-reference
// primitives (`Int32`, `Boolean`, `Null`, `Double`) stay in scratch `val_buf` so primitive properties pay zero VM-stack
// stores, loads, or cleanup writes. Deep nesting or large containers spill cleanly to rooted object/array cells; reviver
// parses live in `parse_record.mk`.

/// Native stack headroom checked before recursive container levels (CT1.8).
const NestReserveBytes: u64 = 32768

/// Value slots reserved once on the VM stack per `ParseText` call for rooting in-flight fast object/array children.
const ValTempsCap: int = 256
const SmallTempsCap: int = 64
const SmallInputBytes: int = 120

/// Maximum distinct string properties buffered for one-shot inline `NewObjectCell` allocation (`<= MaxInlineCap`).
const MaxFastObjProps: u32 = 64

/// Maximum array elements buffered in `val_temps` for exact one-shot `NewLatticeStore` allocation before materializing.
const MaxFastArrElems: u32 = 64

/// The parser state for one `ParseText` invocation (all scratch buffers live in `sc`; key/shape caches persist on `env.jobs`).
view struct Parser {
    buf: []u8
    pos: int
    input_ascii: bool
    fp: u64
    record: bool
    count: u64
    sc: &Arena
    val_temps: runtime.Temps
    val_buf: mut []word.Value
    val_sp: u64
    key_buf: mut []u32
    key_sp: int
    str_buf: List[u8]
    use_cache: bool
    shape_stress: bool
}

/// A parsed value and its parse record (`undefined` without a reviver), or a sentinel in `v`.
struct Parsed {
    v: word.Value
    rec: word.Value
}

/// A parse that stopped with sentinel `r`.
Stop(r: word.Value): Parsed {
    return Parsed(v: r, rec: word.Undefined)
}

/// Native stack check of one nesting level (CT1.8): RangeError when native stack is short (used by revive & stringify).
StackRoom(env: mut runtime.Env): word.Value {
    if !HasStackRoom(&*env, NestReserveBytes) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded")
    }
    return word.True
}

/// Inline capacity bucket `(bucket_index, inline_cap)` for an object of `n <= 64` properties.
ObjInlineBucket(n: u32): (idx: int, cap: u8) {
    if n <= 4 {
        return (idx: 0, cap: 4)
    }
    if n <= 8 {
        return (idx: 1, cap: 8)
    }
    if n <= 16 {
        return (idx: 2, cap: 16)
    }
    if n <= 32 {
        return (idx: 3, cap: 32)
    }
    return (idx: 4, cap: 64)
}

/// Returns (lazily caching on `env.jobs.json_parse_cache`) the realm's ordinary object root shape for `bucket_idx` (`cap`).
Parser.ObjRootShape(&self, env: mut runtime.Env, bucket_idx: int, cap: u8): ?u32 {
    if self.use_cache && env.jobs.json_parse_cache.obj_roots[bucket_idx] != 0 {
        return some(env.jobs.json_parse_cache.obj_roots[bucket_idx])
    }
    sid := env.ss.GetOrCreateRootShape(
        none,
        shape.MakeRootShapeKey(
            cell.InstanceOrdinary,
            realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto),
            cap,
            0,
            env.realm.Subspace(),
            0,
        ),
    ) else {
        _ = runtime.InternalIn(env)
        return none
    }
    if self.use_cache {
        env.jobs.json_parse_cache.obj_roots[bucket_idx] = sid
    }
    return some(sid)
}

/// Returns (lazily caching on `env.jobs.json_parse_cache`) the realm's Array root shape.
Parser.ArrayRootShape(&self, env: mut runtime.Env): ?u32 {
    if self.use_cache && env.jobs.json_parse_cache.arr_root != 0 {
        return some(env.jobs.json_parse_cache.arr_root)
    }
    sid := env.ss.GetOrCreateRootShape(
        none,
        shape.MakeRootShapeKey(
            cell.InstanceArray,
            realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto),
            0,
            1,
            env.realm.Subspace(),
            0,
        ),
    ) else {
        _ = runtime.InternalIn(env)
        return none
    }
    if self.use_cache {
        env.jobs.json_parse_cache.arr_root = sid
    }
    return some(sid)
}

/// Appends `atom` to the direct `key_buf` slice, growing in `self.sc` only if needed.
Parser.PushKey(mut self, atom: u32): OutOfMemory!void {
    if self.key_sp == self.key_buf.Len() {
        nb := try self.sc.Slice[u32](self.key_buf.Len() * 2)
        (mut nb[0..self.key_sp]).CopyFrom(self.key_buf[0..self.key_sp])
        self.key_buf = nb
    }
    self.key_buf[self.key_sp] = atom
    self.key_sp += 1
}

/// SyntaxError at `self.pos`: end of input or unexpected token.
Parser.Bad(&self, env: mut runtime.Env): word.Value {
    if self.pos >= self.buf.Len() {
        return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Unexpected end of JSON input")
    }
    return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Unexpected token in JSON")
}

/// Skips JSON whitespace and returns the next byte, or none at EOF.
Parser.SkipWs(mut self): ?u8 {
    self.pos = SkipWsFast(self.buf, self.pos)
    if self.pos >= self.buf.Len() {
        return none
    }
    return some(self.buf[self.pos])
}

/// Consumes `want` after skipping whitespace, or returns a SyntaxError sentinel.
Parser.Expect(mut self, env: mut runtime.Env, want: u8): word.Value {
    c := self.SkipWs() else {
        return self.Bad(env)
    }
    if c != want {
        return self.Bad(env)
    }
    self.pos += 1
    return word.True
}

/// Stores parsed child `v` at `slot` (`vbase + bit_idx`): heap references are rooted in VM-stack `val_temps` (setting
/// bit `bit_idx` in `*ref_mask`); non-reference primitives go straight into scratch `val_buf` with zero VM-stack writes.
Parser.StoreChild(mut self, vs: mut stack.VmStack, slot: u64, bit_idx: u32, v: word.Value, ref_mask: mut u64) {
    bit := u64(1) << bit_idx
    if (v -% word.RefBase) < word.RefSpan {
        self.val_temps.Store(vs, slot, v)
        *ref_mask = *ref_mask | bit
    } else {
        if (*ref_mask & bit) != 0 {
            self.val_temps.Store(vs, slot, word.Undefined)
            *ref_mask = *ref_mask & ~bit
        }
        self.val_buf[Cast[int](slot)] = v
    }
}

/// Clears ONLY the VM-stack `val_temps` slots marked in `ref_mask` back to `undefined` and restores `self.val_sp = from`.
/// Takes `vs: mut stack.VmStack` (not `mut Env`), so it never counts as a collection point (CS38).
Parser.PopValTempsMasked(mut self, vs: mut stack.VmStack, from: u64, ref_mask: u64) {
    var m := ref_mask
    for m != 0 {
        bit := Cast[u64](math.TrailingZeros64(m))
        self.val_temps.Store(vs, from +% bit, word.Undefined)
        m = m & (m -% 1)
    }
    self.val_sp = from
}

/// Clears `val_temps[from..self.val_sp]` back to `undefined` and restores `self.val_sp = from` (for spilled paths).
Parser.PopValTemps(mut self, vs: mut stack.VmStack, from: u64) {
    var i := from
    for i < self.val_sp {
        self.val_temps.Store(vs, i, word.Undefined)
        i = i +% 1
    }
    self.val_sp = from
}

/// Parses UTF-8 JSON bytes directly without a reviver (ECMA-404 / ECMA-262 JSON Modules).
/// Creates own `"__proto__"` data properties without mutating `[[Prototype]]` and throws `SyntaxError` on any non-JSON input.
export ParseJsonUtf8(env: mut runtime.Env, bytes: []u8): word.Value {
    // Establish a guaranteed top native frame for nested `runtime.Reserve(env, self.fp, 0, ...)` calls.
    top_t := runtime.ReserveTop(env, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, top_t)
    fp := env.s.agent_cx.lumen_fp
    var input_ascii := true
    for b in bytes {
        if b >= 0x80 {
            input_ascii = false
            break
        }
    }
    use_cache := env.jobs.json_parse_cache.Prepare(env.realm.Id(), env.realm.Subspace(), env.cycle.PublicShapeEpoch())
    in_len := bytes.Len()
    use_frame := use_cache && env.jobs.json_parse_cache.active_parses == 0 && in_len <= runtime.JsonInputFrameMaxBytes && (if in_len > 1024 {
        env.jobs.json_parse_cache.PrepareLargeInput()
    } else {
        env.jobs.json_parse_cache.pools_reserved
    })
    var sc := if use_frame {
        Arena.NewIn(env.scratch.Alloc()) else {
            return runtime.InternalIn(env)
        }
    } else {
        env.scratch.Sub() else {
            return runtime.InternalIn(env)
        }
    }
    defer sc.Free()
    return ParseBuffer(env, fp, &sc, bytes, input_ascii, use_cache, false).v
}

/// Parses the whole input, the String in temporary `in_cell` of `input` (reserved in the native frame at `fp`), as one
/// JSON text (ECMA-404: a value with whitespace around it); a SyntaxError for anything after it.
ParseText(env: mut runtime.Env, fp: u64, input: &runtime.Temps, in_cell: u64, record: bool): Parsed {
    flat := env.s.Flatten(word.RefIndex(input.Load(&*env.vs, in_cell))) else {
        return Stop(runtime.InternalIn(env))
    }
    input.Store(mut *env.vs, in_cell, word.EncodeStringUnchecked(flat))
    use_cache := env.jobs.json_parse_cache.Prepare(env.realm.Id(), env.realm.Subspace(), env.cycle.PublicShapeEpoch())
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        return Stop(runtime.InternalIn(env))
    }
    input_ascii := (cl.Flags(flat) & string.FlagAscii) != 0
    in_len := Cast[int](span.len)
    // : Reuse `env.scratch`'s warm 1 MiB current chunk via a LIFO `Arena.NewIn(env.scratch.Alloc)` frame for inputs
    // up to `JsonInputFrameMaxBytes` (~512 KiB) once cache byte pools are pre-reserved, eliminating per-call OS
    // `VirtualAlloc`/`VirtualFree` + page-fault churn while unwinding `env.scratch` back to zero bytes on `sc.Free`.
    use_frame := use_cache && env.jobs.json_parse_cache.active_parses == 0 && in_len <= runtime.JsonInputFrameMaxBytes && (if in_len > 1024 {
        env.jobs.json_parse_cache.PrepareLargeInput()
    } else {
        env.jobs.json_parse_cache.pools_reserved
    })
    var sc := if use_frame {
        Arena.NewIn(env.scratch.Alloc()) else {
            return Stop(runtime.InternalIn(env))
        }
    } else {
        env.scratch.Sub() else {
            return Stop(runtime.InternalIn(env))
        }
    }
    defer sc.Free()
    var small_in: [1024]u8 = [0; 1024]
    buf_mut := if in_len <= 1024 {
        mut small_in[0..in_len]
    } else {
        sc.Slice[u8](in_len) else {
            return Stop(runtime.InternalIn(env))
        }
    }
    if in_len > 0 {
        cl.ReadBytes(span.idx, span.size, span.off, buf_mut)
    }
    return ParseBuffer(env, fp, &sc, buf_mut[..], input_ascii, use_cache, record)
}

// Each pending sibling needs a value and a separator. Small inputs
// therefore rarely spill with 64 entries. The parser still checks space
// at every push and falls back to the rooted slow path on exhaustion.
ParseBuffer(
    env: mut runtime.Env, fp: u64, sc: &Arena, buf: []u8, input_ascii: bool, use_cache: bool, record: bool,
): Parsed {
    if buf.Len() <= SmallInputBytes {
        var vals: [SmallTempsCap]word.Value = [0; SmallTempsCap]
        var keys: [SmallTempsCap]u32 = [0; SmallTempsCap]
        return ParseWithStorage(env, fp, sc, buf, input_ascii, use_cache, record, mut vals, mut keys)
    }
    var vals: [ValTempsCap]word.Value = [0; ValTempsCap]
    var keys: [ValTempsCap]u32 = [0; ValTempsCap]
    return ParseWithStorage(env, fp, sc, buf, input_ascii, use_cache, record, mut vals, mut keys)
}

ParseWithStorage(
    env: mut runtime.Env, fp: u64, sc: &Arena, buf: []u8, input_ascii: bool, use_cache: bool, record: bool,
    vals: mut []word.Value, keys: mut []u32,
): Parsed {
    vt := runtime.Reserve(env, fp, 0, Cast[u64](vals.Len())) else {
        return Stop(word.Exc)
    }
    defer runtime.Release(env, vt)
    if use_cache {
        env.jobs.json_parse_cache.active_parses = env.jobs.json_parse_cache.active_parses +% 1
    }
    var p := Parser(
        buf: buf,
        pos: 0,
        input_ascii: input_ascii,
        fp: fp,
        record: record,
        count: 0,
        sc: sc,
        val_temps: vt,
        val_buf: vals,
        val_sp: 0,
        key_buf: keys,
        key_sp: 0,
        str_buf: List[u8].New(sc),
        use_cache: use_cache,
        shape_stress: shape.ShapeStress(env.s.agent_cx.stress),
    )
    out := ParseTextRun(mut p, env, record)
    if use_cache && env.jobs.json_parse_cache.active_parses > 0 {
        env.jobs.json_parse_cache.active_parses = env.jobs.json_parse_cache.active_parses -% 1
    }
    return out
}

/// Inner dispatch for `ParseText` so `active_parses` is always decremented cleanly without a `defer` borrowing `env`.
ParseTextRun(p: mut Parser, env: mut runtime.Env, record: bool): Parsed {
    if !record {
        v := p.ValueFast(env, 0)
        if v >= word.Exc {
            return Stop(v)
        }
        if p.SkipWs().IsSome() {
            return Stop(p.Bad(env))
        }
        return Parsed(v: v, rec: word.Undefined)
    }
    r := p.ValueRecord(env)
    if r.v >= word.Exc {
        return r
    }
    if p.SkipWs().IsSome() {
        return Stop(p.Bad(env))
    }
    return r
}

/// Fast non-reviver value parser: zero `Reserve`/`Release` on primitives, inline literal matching, direct numbers,
/// SIMD strings, one-shot inline objects, and exact-sized packed arrays.
Parser.ValueFast(mut self, env: mut runtime.Env, depth: u32): word.Value {
    self.count += 1
    if (self.count & 4095) == 4095 && runtime.TermPending(&*env) {
        return word.Term
    }
    n := self.buf.Len()
    if self.pos < n && self.buf[self.pos] <= 0x20 {
        self.pos = SkipWsFast(self.buf, self.pos)
    }
    if self.pos >= n {
        return self.Bad(env)
    }
    c := self.buf[self.pos]
    if c == 0x22 {
        self.pos += 1
        return self.ParseStringVal(env)
    }
    if c == 0x7B {
        return self.ObjectFast(env, depth)
    }
    if c == 0x5B {
        return self.ArrayFast(env, depth)
    }
    if c >= 0x31 && c <= 0x39 {
        var acc: u32 = u32(c - 0x30)
        var p := self.pos + 1
        var lim := self.pos + 9
        if lim > n {
            lim = n
        }
        for p < lim {
            d := self.buf[p]
            if d < 0x30 || d > 0x39 {
                break
            }
            acc = acc *% 10 +% u32(d - 0x30)
            p += 1
        }
        if p >= n {
            self.pos = p
            return (u64(word.TagInt32) << 48) | u64(acc)
        }
        t := self.buf[p]
        if t != 0x2E && t != 0x65 && t != 0x45 && (t < 0x30 || t > 0x39) {
            self.pos = p
            return (u64(word.TagInt32) << 48) | u64(acc)
        }
        ns := ScanNumberFast(self.buf, self.pos)
        self.pos = ns.next_pos
        if !ns.ok {
            return self.Bad(env)
        }
        return ns.v
    }
    if c == 0x2D || c == 0x30 {
        ns := ScanNumberFast(self.buf, self.pos)
        self.pos = ns.next_pos
        if !ns.ok {
            return self.Bad(env)
        }
        return ns.v
    }
    if c == 0x74 {
        if self.pos + 4 <= n && self.buf[self.pos + 1] == 0x72 && self.buf[self.pos + 2] == 0x75 && self.buf[self.pos + 3] == 0x65 {
            self.pos += 4
            return word.True
        }
        return self.BadLiteral(env, "true")
    }
    if c == 0x66 {
        if self.pos + 5 <= n && self.buf[self.pos + 1] == 0x61 && self.buf[self.pos + 2] == 0x6C && self.buf[self.pos + 3] == 0x73 && self.buf[self.pos + 4] == 0x65 {
            self.pos += 5
            return word.False
        }
        return self.BadLiteral(env, "false")
    }
    if c == 0x6E {
        if self.pos + 4 <= n && self.buf[self.pos + 1] == 0x75 && self.buf[self.pos + 2] == 0x6C && self.buf[self.pos + 3] == 0x6C {
            self.pos += 4
            return word.Null
        }
        return self.BadLiteral(env, "null")
    }
    return self.Bad(env)
}

/// Advances `self.pos` to the first mismatching byte of `text` so `Bad(env)` distinguishes EOF vs unexpected token.
Parser.BadLiteral(mut self, env: mut runtime.Env, text: str): word.Value {
    for want in text.AsBytes() {
        if self.pos >= self.buf.Len() || self.buf[self.pos] != want {
            return self.Bad(env)
        }
        self.pos += 1
    }
    return self.Bad(env)
}

/// Parses a JSON string value after its opening `"` using SIMD scanning and `NewFlatTrustedAscii`/`NewFlatTrustedWtf8`.
Parser.ParseStringVal(mut self, env: mut runtime.Env): word.Value {
    start := self.pos
    scan := ScanPlainString(self.buf, start, self.input_ascii)
    if scan.kind == ScanQuote {
        self.pos = scan.end + 1
        if scan.end == start {
            return (u64(word.TagString) << 48) | u64(env.names.empty)
        }
        if scan.ascii {
            s := env.s.NewFlatTrustedAscii(self.buf[start..scan.end]) else err {
                return array.StringFault(env, err)
            }
            return (u64(word.TagString) << 48) | u64(s)
        }
        s := env.s.NewFlatTrustedWtf8(self.buf[start..scan.end]) else err {
            return array.StringFault(env, err)
        }
        return (u64(word.TagString) << 48) | u64(s)
    }
    if scan.kind == ScanBad {
        self.pos = scan.end
        return self.Bad(env)
    }
    dec := DecodeEscapedString(self.buf, start, scan.end, scan.ascii, self.input_ascii, mut self.str_buf)
    self.pos = dec.end
    if dec.oom {
        return runtime.InternalIn(env)
    }
    if !dec.ok {
        return self.Bad(env)
    }
    bs := self.str_buf.Items()
    if bs.Len() == 0 {
        return (u64(word.TagString) << 48) | u64(env.names.empty)
    }
    if dec.ascii {
        s := env.s.NewFlatTrustedAscii(bs) else err {
            return array.StringFault(env, err)
        }
        return (u64(word.TagString) << 48) | u64(s)
    }
    s := env.s.NewFlatTrustedWtf8(bs) else err {
        return array.StringFault(env, err)
    }
    return (u64(word.TagString) << 48) | u64(s)
}

/// Interns `buf[start..end]` via the agent-persistent `env.jobs.json_parse_cache` key cache (pinned T14 atoms).
InternKeyPersistent(env: mut runtime.Env, buf: []u8, start: int, end: int): ?KeyInfo {
    klen := end - start
    slice := buf[start..end]
    h := HashKeyFast(slice)
    if env.jobs.json_parse_cache.initialized {
        slot := Cast[int](h & runtime.JsonKeyCacheMask)
        e := env.jobs.json_parse_cache.key_cache.Items()[slot]
        if e.atom != 0 && e.hash == h && Cast[int](e.len) == klen {
            off := Cast[int](e.off)
            kb := env.jobs.json_parse_cache.key_bytes.Items()
            if off + klen <= kb.Len() && BytesEqFast(kb[off..off + klen], slice) {
                return some(KeyInfo(atom: e.atom, is_index: e.is_index))
            }
        }
    }
    atom := env.s.InternBytes(env.atoms, slice) else err {
        _ = array.StringFault(env, err)
        return none
    }
    is_idx := (env.s.Cells().Flags(atom) & string.FlagArrayIndex) != 0
    if env.jobs.json_parse_cache.initialized && klen <= 128 {
        if env.jobs.json_parse_cache.key_bytes.Len() + klen > runtime.JsonKeyCacheMaxBytes {
            env.jobs.json_parse_cache.ClearKeys()
        }
        off := env.jobs.json_parse_cache.key_bytes.Len()
        var ok := true
        env.jobs.json_parse_cache.key_bytes.Extend(slice) else {
            ok = false
        }
        if ok {
            slot := Cast[int](h & runtime.JsonKeyCacheMask)
            env.jobs.json_parse_cache.key_cache.ItemsMut()[slot] = runtime.JsonKeyCacheEntry(
                hash: h,
                off: Trunc[u32](Cast[u64](off)),
                len: Trunc[u32](Cast[u64](klen)),
                atom: atom,
                is_index: is_idx,
            )
        }
    }
    return some(KeyInfo(atom: atom, is_index: is_idx))
}

/// Parses a JSON object key string after its opening `"` via the agent-persistent key cache.
Parser.ParseStringKey(mut self, env: mut runtime.Env): ?KeyInfo {
    start := self.pos
    scan := ScanPlainString(self.buf, start, self.input_ascii)
    if scan.kind == ScanQuote {
        self.pos = scan.end + 1
        return InternKeyPersistent(env, self.buf, start, scan.end)
    }
    if scan.kind == ScanBad {
        self.pos = scan.end
        _ = self.Bad(env)
        return none
    }
    dec := DecodeEscapedString(self.buf, start, scan.end, scan.ascii, self.input_ascii, mut self.str_buf)
    self.pos = dec.end
    if dec.oom {
        _ = runtime.InternalIn(env)
        return none
    }
    if !dec.ok {
        _ = self.Bad(env)
        return none
    }
    atom := env.s.InternBytes(env.atoms, self.str_buf.Items()) else err {
        _ = array.StringFault(env, err)
        return none
    }
    is_idx := (env.s.Cells().Flags(atom) & string.FlagArrayIndex) != 0
    return some(KeyInfo(atom: atom, is_index: is_idx))
}
