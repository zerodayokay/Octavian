// Why: Implements the streaming `JSON.parse` scanner, recursive-descent parser, and parse-record builder.
// What: Internal `Parser`, `Src`, `Parsed`, `Record`, and `ParseText` helpers.
// How: Implements ECMA-262 25.5.2 and ECMA-404 in one pass over a stack window of flattened WTF-8 bytes, checking native stack room per nesting level, polling every 4,096 values, and rooting frame temporaries.

import builtins.array
import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.realm
import oct_object.shape
import oct_object.string
import runtime
import std.math

// JSON.parse's scanner and parser: copies the flattened input once
// into a scratch sub-arena slice for direct SIMD scanning (`parse_scan.mk`), caches repeated object keys in a 256-entry
// parser-local `KeyCache`, caches repeated object schemas in a 256-entry 2-way `ShapeTemplate` predictive matcher (skipping
// key scanning, hashing, interning, bloom-filtering, and shape-transition verification on repeated schemas), and allocates
// plain objects with sized inline slots (`4/8/16/32/64`, 0 overflow stores) in one `closure.NewObjectCell` call and packed
// arrays in one exact `NewLatticeStore` call.
// Rooting: a single 256-slot VM-stack value buffer (`val_temps`) is reserved once per `ParseText` call;
// heap references (`IsReference`) are rooted in `val_temps` (tracked by a 64-bit `ref_mask`), while non-reference
// primitives (`Int32`, `Boolean`, `Null`, `Double`) stay in scratch `val_buf` so primitive properties pay zero VM-stack
// stores, loads, or cleanup writes. Deep nesting or large containers spill cleanly to rooted object/array cells; reviver
// parses live in `parse_record.mk`.

/// Native stack headroom checked before recursive container levels (CT1.8).
const NestReserveBytes: u64 = 32768

/// Value slots reserved once on the VM stack per `ParseText` call for rooting in-flight fast object/array children.
const ValTempsCap: u64 = 256

/// Maximum distinct string properties buffered for one-shot inline `NewObjectCell` allocation (`<= MaxInlineCap`).
const MaxFastObjProps: u32 = 64

/// Maximum array elements buffered in `val_temps` for exact one-shot `NewLatticeStore` allocation before materializing.
const MaxFastArrElems: u32 = 64

/// Direct-mapped shape-sequence cache capacity (128 entries).
const ShapeCacheSize: int = 128
const ShapeCacheMask: u32 = 127

/// 2-way set-associative predictive `ShapeTemplate` cache (128 buckets x 2 ways = 256 entries).
const ShapeTplCount: int = 256
const ShapeTplBucketMask: u32 = 127

/// Cap on raw key bytes stored inside `ShapeTemplate` per `ParseText` call.
const MaxTplBytes: int = 32768

/// One cached mapping from a key-atom sequence hash + count to its final shape id (all `AttrDefaultData` add edges).
struct ShapeCacheEntry {
    seq_hash: u32
    prop_count: u16
    shape_id: u32
}

/// One predictive schema template keyed by `first_atom` (key 0's atom): stores the final `shape_id`, all `prop_count`
/// key atoms in `tpl_atoms[atoms_base..]`, and raw unescaped key bytes for keys `1..prop_count-1` in `tpl_bytes`.
struct ShapeTemplate {
    first_atom: u32
    shape_id: u32
    prop_count: u16
    atoms_base: u32
    offs_base: u32
}

/// The parser state for one `ParseText` invocation (all scratch buffers live in `sc`).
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
    key_cache: mut []KeyCacheEntry
    shape_cache: mut []ShapeCacheEntry
    tpls: mut []ShapeTemplate
    tpl_bytes: JsonBuf
    tpl_atoms: mut []u32
    tpl_atoms_len: int
    tpl_offs: mut []u32
    tpl_offs_len: int
    obj_roots: [5]u32
    arr_root: u32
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

/// Returns (lazily caching) the realm's ordinary object root shape for inline-capacity bucket `bucket_idx` (`cap`).
Parser.ObjRootShape(mut self, env: mut runtime.Env, bucket_idx: int, cap: u8): ?u32 {
    if self.obj_roots[bucket_idx] != 0 {
        return some(self.obj_roots[bucket_idx])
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
    self.obj_roots[bucket_idx] = sid
    return some(sid)
}

/// Returns (lazily caching) the realm's Array root shape.
Parser.ArrayRootShape(mut self, env: mut runtime.Env): ?u32 {
    if self.arr_root != 0 {
        return some(self.arr_root)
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
    self.arr_root = sid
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

/// Grows `self.tpl_atoms` to hold at least `need` more entries.
Parser.EnsureTplAtoms(mut self, need: int): OutOfMemory!void {
    if need <= self.tpl_atoms.Len() - self.tpl_atoms_len {
        return
    }
    var next := self.tpl_atoms.Len() * 2
    if next < self.tpl_atoms_len + need {
        next = self.tpl_atoms_len + need
    }
    nb := try self.sc.Slice[u32](next)
    if self.tpl_atoms_len > 0 {
        (mut nb[0..self.tpl_atoms_len]).CopyFrom(self.tpl_atoms[0..self.tpl_atoms_len])
    }
    self.tpl_atoms = nb
}

/// Grows `self.tpl_offs` to hold at least `need` more entries.
Parser.EnsureTplOffs(mut self, need: int): OutOfMemory!void {
    if need <= self.tpl_offs.Len() - self.tpl_offs_len {
        return
    }
    var next := self.tpl_offs.Len() * 2
    if next < self.tpl_offs_len + need {
        next = self.tpl_offs_len + need
    }
    nb := try self.sc.Slice[u32](next)
    if self.tpl_offs_len > 0 {
        (mut nb[0..self.tpl_offs_len]).CopyFrom(self.tpl_offs[0..self.tpl_offs_len])
    }
    self.tpl_offs = nb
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
/// Takes `vs: mut stack.VmStack` (not `mut Env`), so it never counts as a collection point.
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

/// Parses the whole input, the String in temporary `in_cell` of `input` (reserved in the native frame at `fp`), as one
/// JSON text (ECMA-404: a value with whitespace around it); a SyntaxError for anything after it.
ParseText(env: mut runtime.Env, fp: u64, input: &runtime.Temps, in_cell: u64, record: bool): Parsed {
    flat := env.s.Flatten(word.RefIndex(input.Load(&*env.vs, in_cell))) else {
        return Stop(runtime.InternalIn(env))
    }
    input.Store(mut *env.vs, in_cell, word.EncodeStringUnchecked(flat))
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        return Stop(runtime.InternalIn(env))
    }
    input_ascii := (cl.Flags(flat) & string.FlagAscii) != 0
    var sc := env.scratch.Sub() else {
        return Stop(runtime.InternalIn(env))
    }
    defer sc.Free()
    in_len := Cast[int](span.len)
    buf_mut := sc.Slice[u8](in_len) else {
        return Stop(runtime.InternalIn(env))
    }
    if in_len > 0 {
        cl.ReadBytes(span.idx, span.size, span.off, buf_mut)
    }
    vbuf := sc.Slice[word.Value](Cast[int](ValTempsCap)) else {
        return Stop(runtime.InternalIn(env))
    }
    kbuf := sc.Slice[u32](256) else {
        return Stop(runtime.InternalIn(env))
    }
    kc := sc.Slice[KeyCacheEntry](KeyCacheSize) else {
        return Stop(runtime.InternalIn(env))
    }
    for i in 0..KeyCacheSize {
        kc[i] = KeyCacheEntry(hash: 0, off: 0, len: 0, atom: 0, is_index: false)
    }
    shc := sc.Slice[ShapeCacheEntry](ShapeCacheSize) else {
        return Stop(runtime.InternalIn(env))
    }
    for i in 0..ShapeCacheSize {
        shc[i] = ShapeCacheEntry(seq_hash: 0, prop_count: 0, shape_id: 0)
    }
    tpls := sc.Slice[ShapeTemplate](ShapeTplCount) else {
        return Stop(runtime.InternalIn(env))
    }
    for i in 0..ShapeTplCount {
        tpls[i] = ShapeTemplate(first_atom: 0, shape_id: 0, prop_count: 0, atoms_base: 0, offs_base: 0)
    }
    tpl_bytes := NewJsonBuf(&sc, 256) else {
        return Stop(runtime.InternalIn(env))
    }
    tpl_atoms := sc.Slice[u32](64) else {
        return Stop(runtime.InternalIn(env))
    }
    tpl_offs := sc.Slice[u32](64) else {
        return Stop(runtime.InternalIn(env))
    }
    vt := runtime.Reserve(env, fp, 0, ValTempsCap) else {
        return Stop(word.Exc)
    }
    defer runtime.Release(env, vt)
    var p := Parser(
        buf: buf_mut[..],
        pos: 0,
        input_ascii: input_ascii,
        fp: fp,
        record: record,
        count: 0,
        sc: &sc,
        val_temps: vt,
        val_buf: vbuf,
        val_sp: 0,
        key_buf: kbuf,
        key_sp: 0,
        str_buf: List[u8].New(&sc),
        key_cache: kc,
        shape_cache: shc,
        tpls: tpls,
        tpl_bytes: tpl_bytes,
        tpl_atoms: tpl_atoms,
        tpl_atoms_len: 0,
        tpl_offs: tpl_offs,
        tpl_offs_len: 0,
        obj_roots: [0; 5],
        arr_root: 0,
        shape_stress: shape.ShapeStress(env.s.agent_cx.stress),
    )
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

/// Parses a JSON object key string after its opening `"` via the parser-local `KeyCache`.
Parser.ParseStringKey(mut self, env: mut runtime.Env): ?KeyInfo {
    start := self.pos
    scan := ScanPlainString(self.buf, start, self.input_ascii)
    if scan.kind == ScanQuote {
        self.pos = scan.end + 1
        return InternKeyCached(env, mut self.key_cache[..], self.buf, start, scan.end)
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
