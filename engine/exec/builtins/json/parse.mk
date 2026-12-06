// Why: Implements the streaming `JSON.parse` scanner, recursive-descent parser, and parse-record builder.
// What: Internal `Parser`, `Src`, `Parsed`, `Record`, and `ParseText` helpers.
// How: Implements ECMA-262 25.5.2 and ECMA-404 in one pass over a stack window of flattened WTF-8 bytes, checking native stack room per nesting level, polling every 4,096 values, and rooting frame temporaries.

import builtins.array
import oct_base.num
import oct_heap.roots
import oct_heap.word
import oct_object.realm
import oct_object.string
import oct_object.value
import runtime

/// The input window's bytes.
const WinBytes: int = 4096

/// The native stack one nesting level of the parser, the serializer or the reviver needs before it recurses: its
/// frames, the stack buffers they hold (a piece or a run) and the calls they make.
const NestReserveBytes: u64 = 32768

/// The longest number token parsed from a stack buffer; a longer one goes through StringToNumber on a String.
const NumberBytes: int = 128

/// The bytes a string's escapes and multi-byte sequences gather in before they join the builder.
const RunBytes: int = 256

/// The piece a token's source text is read in (Source): a token this long or shorter needs no builder.
const SourceBytes: int = 256

/// The input as the parser reads it: the flat string's length, the read position, and the window over it.
struct Src {
    len: u64
    pos: u64
    win: [WinBytes]u8
    win_at: u64
    win_len: int
}

/// The parser: its input, the native frame it reserves in (`fp`) and the temporary holding the flat input String
/// (`cell` of `input`), whether it makes parse records (a reviver was given), and the values made (for periodic interrupt polling).
struct Parser {
    src: Src
    fp: u64
    input: runtime.Temps
    cell: u64
    record: bool
    count: u64
}

/// The temporaries of a record [value, more] and of one nesting level: the value (a primitive, or the level's object
/// or array), `more` (a primitive's source text, or the level's entries or elements), the record array once made, and
/// a member's or element's record while its value is stored and a member's key while its value is parsed (a level's
/// only).
const RecValue: u64 = 0
const RecMore: u64 = 1
const RecSelf: u64 = 2
const RecCells: u64 = 3
const LevelMember: u64 = 3
const LevelKey: u64 = 4
const LevelCells: u64 = 5

/// A parsed value and its parse record (undefined without a reviver), or a sentinel in `v`.
struct Parsed {
    v: word.Value
    rec: word.Value
}

/// A parse that stopped with sentinel `r`.
Stop(r: word.Value): Parsed {
    return Parsed(v: r, rec: word.Undefined)
}

/// The byte at the read position, refilling the window when it is past it; none at the end of the input.
Parser.Peek(mut self, env: mut runtime.Env): ?u8 {
    rel := self.src.pos -% self.src.win_at
    if self.src.pos >= self.src.win_at && rel < Trunc[u64](self.src.win_len) {
        return some(self.src.win[Cast[int](rel)])
    }
    if self.src.pos >= self.src.len {
        return none
    }
    left := self.src.len - self.src.pos
    n := if left < u64(WinBytes) { Cast[int](left) } else { WinBytes }
    span := self.Span(env) else {
        return none
    }
    env.s.Cells().ReadBytes(span.idx, span.size, span.off +% self.src.pos, mut self.src.win[0..n])
    self.src.win_at = self.src.pos
    self.src.win_len = n
    return some(self.src.win[0])
}

/// The input's span, read again from its temporary: a collection may have moved the String since the last read.
Parser.Span(&self, env: mut runtime.Env): ?string.Span {
    span := env.s.Cells().SpanOf(word.RefIndex(self.input.Load(&*env.vs, self.cell))) else {
        return none
    }
    return some(span)
}

/// Skips JSON whitespace (tab, newline, carriage return, space) and returns the next byte, none at the end.
Parser.SkipWs(mut self, env: mut runtime.Env): ?u8 {
    for {
        c := self.Peek(env) else {
            return none
        }
        if c != 0x20 && c != 0x09 && c != 0x0A && c != 0x0D {
            return some(c)
        }
        self.src.pos += 1
    }
}

/// The SyntaxError at the read position: the end of the input or an unexpected character.
Parser.Bad(mut self, env: mut runtime.Env): word.Value {
    if self.Peek(env).IsNone() {
        return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Unexpected end of JSON input")
    }
    return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Unexpected token in JSON")
}

/// Consumes byte `want` or fails with a SyntaxError.
Parser.Expect(mut self, env: mut runtime.Env, want: u8): word.Value {
    c := self.SkipWs(env) else {
        return self.Bad(env)
    }
    if c != want {
        return self.Bad(env)
    }
    self.src.pos += 1
    return word.True
}

/// Parses the whole input, the String in temporary `cell` of `input` (reserved in the native frame at `fp`), as one
/// JSON text (ECMA-404: a value with whitespace around it); a SyntaxError for anything after it. The flattened input
/// replaces the String in its temporary.
ParseText(env: mut runtime.Env, fp: u64, input: &runtime.Temps, cell: u64, record: bool): Parsed {
    flat := env.s.Flatten(word.RefIndex(input.Load(&*env.vs, cell))) else {
        return Stop(runtime.InternalIn(env))
    }
    input.Store(mut *env.vs, cell, word.EncodeStringUnchecked(flat))
    span := env.s.Cells().SpanOf(flat) else {
        return Stop(runtime.InternalIn(env))
    }
    var p := Parser(src: Src(len: span.len, pos: 0, win: [0; WinBytes], win_at: 0, win_len: 0), fp: fp, input: *input, cell: cell, record: record, count: 0)
    r := p.Value(env)
    if word.IsSentinel(r.v) {
        return r
    }
    v_r := PushJsonRoot(env.root_scope, r.v)
    defer v_r.Pop()
    rec_r := PushJsonRoot(env.root_scope, r.rec)
    defer rec_r.Pop()
    if p.SkipWs(env).IsSome() {
        return Stop(p.Bad(env))
    }
    return Parsed(v: v_r.Get(), rec: rec_r.Get())
}

/// One JSON value at the read position.
Parser.Value(mut self, env: mut runtime.Env): Parsed {
    self.count += 1
    poll := array.Poll(env, self.count)
    if word.IsSentinel(poll) {
        return Stop(poll)
    }
    c := self.SkipWs(env) else {
        return Stop(self.Bad(env))
    }
    if c == 0x7B {
        return self.Object(env)
    }
    if c == 0x5B {
        return self.Array(env)
    }
    start := self.src.pos
    var v := word.Undefined
    if c == 0x22 {
        self.src.pos += 1
        v = self.String(env, false)
    } else if c == 0x2D || (c >= 0x30 && c <= 0x39) {
        v = self.Number(env)
    } else if c == 0x74 {
        v = self.Literal(env, "true", word.True)
    } else if c == 0x66 {
        v = self.Literal(env, "false", word.False)
    } else if c == 0x6E {
        v = self.Literal(env, "null", word.Null)
    } else {
        v = self.Bad(env)
    }
    if word.IsSentinel(v) || !self.record {
        return Parsed(v: v, rec: word.Undefined)
    }
    // A primitive's record holds the source text its token matched (25.5.2.4 step 3.a.iii).
    t := runtime.Reserve(env, self.fp, 0, RecCells) else {
        return Stop(word.Exc)
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, RecValue, v)
    return self.PrimitiveRecord(env, &t, start)
}

/// The record of the primitive in temporary RecValue of `t`, whose token began at `start`.
Parser.PrimitiveRecord(mut self, env: mut runtime.Env, t: &runtime.Temps, start: u64): Parsed {
    source := self.Source(env, start, self.src.pos)
    if word.IsSentinel(source) {
        return Stop(source)
    }
    t.Store(mut *env.vs, RecMore, source)
    return Record(env, t)
}

/// The value in temporary RecValue of `t` and its parse record [value, more] (see the module comment), made from
/// temporaries RecValue and RecMore into RecSelf; a sentinel in `v` when an allocation fails.
Record(env: mut runtime.Env, t: &runtime.Temps): Parsed {
    rec := array.NewArray(env, 0)
    if word.IsSentinel(rec) {
        return Stop(rec)
    }
    t.Store(mut *env.vs, RecSelf, rec)
    r0 := array.StoreElement(env, word.RefIndex(t.Load(&*env.vs, RecSelf)), 0, t.Load(&*env.vs, RecValue))
    if word.IsSentinel(r0) {
        return Stop(r0)
    }
    r1 := array.StoreElement(env, word.RefIndex(t.Load(&*env.vs, RecSelf)), 1, t.Load(&*env.vs, RecMore))
    if word.IsSentinel(r1) {
        return Stop(r1)
    }
    return Parsed(v: t.Load(&*env.vs, RecValue), rec: t.Load(&*env.vs, RecSelf))
}

/// The input's bytes `[from, to)` as a String (a token's source text): a short token is copied once and made flat,
/// with no reservation; a longer one goes through the builder, its pieces in BuilderCells temporaries of the parse's
/// frame.
Parser.Source(mut self, env: mut runtime.Env, from: u64, to: u64): word.Value {
    if to - from <= u64(SourceBytes) {
        var tmp: [SourceBytes]u8 = [0; SourceBytes]
        n := Cast[int](to - from)
        span := self.Span(env) else {
            return runtime.InternalIn(env)
        }
        env.s.Cells().ReadBytes(span.idx, span.size, span.off +% from, mut tmp[0..n])
        return array.NewString(env, tmp[0..n])
    }
    t := runtime.Reserve(env, self.fp, 0, array.BuilderCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return self.LongSource(env, &t, from, to)
}

/// Source's long path over the builder's temporaries `t`.
Parser.LongSource(mut self, env: mut runtime.Env, t: &runtime.Temps, from: u64, to: u64): word.Value {
    var b := array.NewRootedBuilder(t, 0)
    var tmp: [SourceBytes]u8 = [0; SourceBytes]
    var at := from
    for at < to {
        var n := if to - at < u64(SourceBytes) { Cast[int](to - at) } else { SourceBytes }
        // The span is read again for each piece: the builder's flush allocates, which may move the input.
        span := self.Span(env) else {
            return runtime.InternalIn(env)
        }
        env.s.Cells().ReadBytes(span.idx, span.size, span.off +% at, mut tmp[0..n])
        n = WholeSequences(tmp[0..n], at +% Trunc[u64](n) < to)
        r := b.Bytes(env, tmp[0..n])
        if word.IsSentinel(r) {
            return r
        }
        at += Trunc[u64](n)
    }
    return b.Finish(env)
}

/// The literal `text` (true, false, null) at the read position, giving `v`.
Parser.Literal(mut self, env: mut runtime.Env, text: str, v: word.Value): word.Value {
    v_r := PushJsonRoot(env.root_scope, v)
    defer v_r.Pop()
    for c in text.AsBytes() {
        got := self.Peek(env) else {
            return self.Bad(env)
        }
        if got != c {
            return self.Bad(env)
        }
        self.src.pos += 1
    }
    return v_r.Get()
}

/// The native stack check of one nesting level: a RangeError when the stack is short.
StackRoom(env: mut runtime.Env): word.Value {
    var h := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        return runtime.InternalIn(env)
    }
    if word.IsSentinel(runtime.CheckStack(mut h, NestReserveBytes)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded")
    }
    return word.True
}

/// A JSON object at the read position (`{`): a new ordinary object with each member a data property, the last of a
/// repeated key winning.
Parser.Object(mut self, env: mut runtime.Env): Parsed {
    room := StackRoom(env)
    if word.IsSentinel(room) {
        return Stop(room)
    }
    self.src.pos += 1
    t := runtime.Reserve(env, self.fp, 0, LevelCells) else {
        return Stop(word.Exc)
    }
    defer runtime.Release(env, t)
    return self.ObjectIn(env, &t)
}

/// Object's body over its level's temporaries `t`: the object in RecValue, its entries by key in RecMore.
Parser.ObjectIn(mut self, env: mut runtime.Env, t: &runtime.Temps): Parsed {
    obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(obj) {
        return Stop(obj)
    }
    t.Store(mut *env.vs, RecValue, obj)
    if self.record {
        entries := NullProtoObject(env)
        if word.IsSentinel(entries) {
            return Stop(entries)
        }
        t.Store(mut *env.vs, RecMore, entries)
    }
    c := self.SkipWs(env) else {
        return Stop(self.Bad(env))
    }
    if c == 0x7D {
        self.src.pos += 1
        return self.Done(env, t)
    }
    for {
        m := self.Member(env, t)
        if word.IsSentinel(m) {
            return Stop(m)
        }
        next := self.SkipWs(env) else {
            return Stop(self.Bad(env))
        }
        self.src.pos += 1
        if next == 0x7D {
            return self.Done(env, t)
        }
        if next != 0x2C {
            self.src.pos -= 1
            return Stop(self.Bad(env))
        }
    }
}

/// The finished object or array of level `t` and, with records, its record [value, entries or elements].
Parser.Done(mut self, env: mut runtime.Env, t: &runtime.Temps): Parsed {
    if !self.record {
        return Parsed(v: t.Load(&*env.vs, RecValue), rec: word.Undefined)
    }
    return Record(env, t)
}

/// One member `"key": value` of the object of level `t`: CreateDataProperty(obj, key, value), and its record under
/// the key in the entries.
Parser.Member(mut self, env: mut runtime.Env, t: &runtime.Temps): word.Value {
    q := self.Expect(env, 0x22)
    if word.IsSentinel(q) {
        return q
    }
    key := self.String(env, true)
    if word.IsSentinel(key) {
        return key
    }
    // The key is an atom: it never moves, and its temporary keeps it alive across the value's parse.
    t.Store(mut *env.vs, LevelKey, key)
    colon := self.Expect(env, 0x3A)
    if word.IsSentinel(colon) {
        return colon
    }
    v := self.Value(env)
    if word.IsSentinel(v.v) {
        return v.v
    }
    t.Store(mut *env.vs, LevelMember, v.rec)
    atom := word.RefIndex(t.Load(&*env.vs, LevelKey))
    d := runtime.GenericDefineNamed(env, t.Load(&*env.vs, RecValue), atom, v.v)
    if word.IsSentinel(d) || !self.record {
        return d
    }
    return runtime.GenericDefineNamed(env, t.Load(&*env.vs, RecMore), word.RefIndex(t.Load(&*env.vs, LevelKey)), t.Load(&*env.vs, LevelMember))
}

/// A new object with a null prototype and no properties (a record's entries by key, which no inherited key may
/// answer).
NullProtoObject(env: mut runtime.Env): word.Value {
    o := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(o) {
        return o
    }
    o_r := PushJsonRoot(env.root_scope, o)
    defer o_r.Pop()
    r := runtime.SetPrototypeOf(env, word.RefIndex(o_r.Get()), word.Null)
    return if word.IsSentinel(r) { r } else { o_r.Get() }
}

/// A JSON array at the read position (`[`): a new array of its elements.
Parser.Array(mut self, env: mut runtime.Env): Parsed {
    room := StackRoom(env)
    if word.IsSentinel(room) {
        return Stop(room)
    }
    self.src.pos += 1
    t := runtime.Reserve(env, self.fp, 0, LevelCells) else {
        return Stop(word.Exc)
    }
    defer runtime.Release(env, t)
    return self.ArrayIn(env, &t)
}

/// Array's body over its level's temporaries `t`: the array in RecValue, its elements' records in RecMore.
Parser.ArrayIn(mut self, env: mut runtime.Env, t: &runtime.Temps): Parsed {
    arr := array.NewArray(env, 0)
    if word.IsSentinel(arr) {
        return Stop(arr)
    }
    t.Store(mut *env.vs, RecValue, arr)
    if self.record {
        elems := array.NewArray(env, 0)
        if word.IsSentinel(elems) {
            return Stop(elems)
        }
        t.Store(mut *env.vs, RecMore, elems)
    }
    c := self.SkipWs(env) else {
        return Stop(self.Bad(env))
    }
    if c == 0x5D {
        self.src.pos += 1
        return self.Done(env, t)
    }
    var n: u32 = 0
    for {
        v := self.Value(env)
        if word.IsSentinel(v.v) {
            return v
        }
        t.Store(mut *env.vs, LevelMember, v.rec)
        r := array.StoreElement(env, word.RefIndex(t.Load(&*env.vs, RecValue)), n, v.v)
        if word.IsSentinel(r) {
            return Stop(r)
        }
        if self.record {
            e := array.StoreElement(env, word.RefIndex(t.Load(&*env.vs, RecMore)), n, t.Load(&*env.vs, LevelMember))
            if word.IsSentinel(e) {
                return Stop(e)
            }
        }
        n += 1
        next := self.SkipWs(env) else {
            return Stop(self.Bad(env))
        }
        self.src.pos += 1
        if next == 0x5D {
            return self.Done(env, t)
        }
        if next != 0x2C {
            self.src.pos -= 1
            return Stop(self.Bad(env))
        }
    }
}

/// A JSON string after its opening quote, as a String (an atom when `key`): the window's bytes when the whole token
/// is there with no escape, else the slow path.
Parser.String(mut self, env: mut runtime.Env, key: bool): word.Value {
    if self.Peek(env).IsNone() {
        return self.Bad(env)
    }
    rel := Cast[int](self.src.pos - self.src.win_at)
    var i := rel
    for i < self.src.win_len {
        c := self.src.win[i]
        if c == 0x22 {
            self.src.pos += Trunc[u64](i - rel) +% 1
            return Made(env, self.src.win[rel..i], key)
        }
        if c == 0x5C || c < 0x20 {
            break
        }
        i += 1
    }
    return self.SlowString(env, key)
}

/// A String (or atom, `key`) of WTF-8 bytes `b` that hold whole sequences.
Made(env: mut runtime.Env, b: []u8, key: bool): word.Value {
    if key {
        atom := env.s.InternBytes(env.atoms, b) else err {
            return array.StringFault(env, err)
        }
        return word.EncodeStringUnchecked(atom)
    }
    return array.NewString(env, b)
}

/// The run buffer of the slow string path: escapes and sequences gather here before they join the builder, which
/// rejoins a surrogate pair split across two flushes.
struct Run {
    buf: [RunBytes]u8
    n: int
}

/// Appends code unit `u` as WTF-8, rejoining a low surrogate with a high one just before it.
Run.Unit(mut self, u: u32) {
    if u >= 0xDC00 && u <= 0xDFFF && self.n >= 3 && string.EndsWithHigh(self.buf[self.n - 3..self.n]) {
        lo := [u8(0xED), Trunc[u8](0x80 | ((u >> 6) & 0x3F)), Trunc[u8](0x80 | (u & 0x3F))]
        var four: [4]u8 = [0; 4]
        string.JoinPair(self.buf[self.n - 3..self.n], lo[0..3], mut four[0..4])
        self.n -= 3
        for j in 0..4 {
            self.buf[self.n + j] = four[j]
        }
        self.n += 4
        return
    }
    if u < 0x80 {
        self.buf[self.n] = Trunc[u8](u)
        self.n += 1
    } else if u < 0x800 {
        self.buf[self.n] = Trunc[u8](0xC0 | (u >> 6))
        self.buf[self.n + 1] = Trunc[u8](0x80 | (u & 0x3F))
        self.n += 2
    } else {
        self.buf[self.n] = Trunc[u8](0xE0 | (u >> 12))
        self.buf[self.n + 1] = Trunc[u8](0x80 | ((u >> 6) & 0x3F))
        self.buf[self.n + 2] = Trunc[u8](0x80 | (u & 0x3F))
        self.n += 3
    }
}

/// The slow string path: escapes decoded and sequences copied through the run buffer; a control character or a bad
/// escape is a SyntaxError. A string whose bytes fit the run is made from it with no reservation; a longer one goes on
/// through the builder (LongString).
Parser.SlowString(mut self, env: mut runtime.Env, key: bool): word.Value {
    var run := Run(buf: [0; RunBytes], n: 0)
    f := self.FillRun(env, mut run)
    if word.IsSentinel(f) {
        return f
    }
    if f == word.True {
        return Made(env, run.buf[0..run.n], key)
    }
    return self.LongString(env, key, mut run)
}

/// Decodes the string at the read position into `run` until its closing quote (`word.True`, the quote consumed) or
/// until the run is full (`word.False`, for the caller to drain); a SyntaxError sentinel for a control character or a
/// bad escape. Nothing here allocates but the error.
Parser.FillRun(mut self, env: mut runtime.Env, run: mut Run): word.Value {
    for run.n <= RunBytes - 8 {
        c := self.Peek(env) else {
            return self.Bad(env)
        }
        if c == 0x22 {
            self.src.pos += 1
            return word.True
        }
        if c < 0x20 {
            return self.Bad(env)
        }
        if c == 0x5C {
            self.src.pos += 1
            u := self.EscapeUnit(env)
            if u > 0xFFFF {
                return self.Bad(env)
            }
            run.Unit(u)
            continue
        }
        // A sequence's bytes, as they are (the input is WTF-8, T5).
        for _ in 0..string.SeqLen(c) {
            byte := self.Peek(env) else {
                return self.Bad(env)
            }
            run.buf[run.n] = byte
            run.n += 1
            self.src.pos += 1
        }
    }
    return word.False
}

/// SlowString's long path: the full `run` and the rest of the string through the builder, whose pieces live in
/// BuilderCells temporaries of the parse's frame.
Parser.LongString(mut self, env: mut runtime.Env, key: bool, run: mut Run): word.Value {
    t := runtime.Reserve(env, self.fp, 0, array.BuilderCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return self.BuildString(env, key, &t, run)
}

/// LongString's body over the builder's temporaries `t`: drains `run` into the builder and refills it until the
/// closing quote, then the String (an atom when `key`).
Parser.BuildString(mut self, env: mut runtime.Env, key: bool, t: &runtime.Temps, run: mut Run): word.Value {
    var b := array.NewRootedBuilder(t, 0)
    for {
        r := b.Bytes(env, run.buf[0..run.n])
        if word.IsSentinel(r) {
            return r
        }
        run.n = 0
        f := self.FillRun(env, run)
        if word.IsSentinel(f) {
            return f
        }
        if f == word.True {
            break
        }
    }
    r := b.Bytes(env, run.buf[0..run.n])
    if word.IsSentinel(r) {
        return r
    }
    s := b.Finish(env)
    if !key || word.IsSentinel(s) {
        return s
    }
    atom := env.s.Intern(env.atoms, word.RefIndex(s)) else err {
        return array.StringFault(env, err)
    }
    return word.EncodeStringUnchecked(atom)
}

/// The code unit of the escape after a `\` (ECMA-404's escapes), or 0x10000 for a bad one.
Parser.EscapeUnit(mut self, env: mut runtime.Env): u32 {
    c := self.Peek(env) else {
        return 0x10000
    }
    self.src.pos += 1
    return match c {
        0x22 { 0x22 }
        0x5C { 0x5C }
        0x2F { 0x2F }
        0x62 { 0x08 }
        0x66 { 0x0C }
        0x6E { 0x0A }
        0x72 { 0x0D }
        0x74 { 0x09 }
        0x75 { self.Hex4(env) }
        _ { 0x10000 }
    }
}

/// The four hex digits of a `\u` escape, or 0x10000 when they are not four hex digits.
Parser.Hex4(mut self, env: mut runtime.Env): u32 {
    var u: u32 = 0
    for _ in 0..4 {
        c := self.Peek(env) else {
            return 0x10000
        }
        d := HexDigit(c) else {
            return 0x10000
        }
        u = (u << 4) | d
        self.src.pos += 1
    }
    return u
}

/// The value of hex digit `c`, or none.
HexDigit(c: u8): ?u32 {
    if c >= 0x30 && c <= 0x39 {
        return some(u32(c - 0x30))
    }
    if c >= 0x61 && c <= 0x66 {
        return some(u32(c - 0x61) + 10)
    }
    if c >= 0x41 && c <= 0x46 {
        return some(u32(c - 0x41) + 10)
    }
    return none
}

/// A JSON number at the read position (ECMA-404: `-`? int frac? exp?): an Int32 for a short integer, else
/// StringToNumber of its text.
Parser.Number(mut self, env: mut runtime.Env): word.Value {
    start := self.src.pos
    var buf: [NumberBytes]u8 = [0; NumberBytes]
    var n := 0
    var simple := true
    if (self.Peek(env) else { 0 }) == 0x2D {
        n = Keep(mut buf, n, 0x2D)
        self.src.pos += 1
    }
    // int: 0, or a nonzero digit then digits; a digit after a leading zero is the bad character.
    first := self.Peek(env) else {
        return self.Bad(env)
    }
    if first < 0x30 || first > 0x39 {
        return self.Bad(env)
    }
    if first == 0x30 {
        n = Keep(mut buf, n, 0x30)
        self.src.pos += 1
        next := self.Peek(env) else { 0 }
        if next >= 0x30 && next <= 0x39 {
            return self.Bad(env)
        }
    } else {
        n = self.Digits(env, mut buf, n)
    }
    // frac: `.` then digits.
    if (self.Peek(env) else { 0 }) == 0x2E {
        simple = false
        n = Keep(mut buf, n, 0x2E)
        self.src.pos += 1
        before := n
        n = self.Digits(env, mut buf, n)
        if n == before {
            return self.Bad(env)
        }
    }
    // exp: `e` or `E`, a sign, then digits.
    e := self.Peek(env) else { 0 }
    if e == 0x65 || e == 0x45 {
        simple = false
        n = Keep(mut buf, n, 0x65)
        self.src.pos += 1
        sign := self.Peek(env) else { 0 }
        if sign == 0x2B || sign == 0x2D {
            n = Keep(mut buf, n, sign)
            self.src.pos += 1
        }
        before := n
        n = self.Digits(env, mut buf, n)
        if n == before {
            return self.Bad(env)
        }
    }
    long := n >= NumberBytes
    kept := if long { NumberBytes } else { n }
    return self.NumberValue(env, buf[0..kept], long, simple, start)
}

/// Appends byte `c` to the number buffer when it fits; the count goes on past it, marking the token long.
Keep(buf: mut [NumberBytes]u8, n: int, c: u8): int {
    if n < NumberBytes {
        buf[n] = c
    }
    return n + 1
}

/// Consumes a run of digits into the buffer; the new count (past NumberBytes when the run overflowed it).
Parser.Digits(mut self, env: mut runtime.Env, buf: mut [NumberBytes]u8, n0: int): int {
    var n := n0
    for {
        c := self.Peek(env) else {
            return n
        }
        if c < 0x30 || c > 0x39 {
            return n
        }
        n = Keep(buf, n, c)
        self.src.pos += 1
    }
}

/// The Number of a scanned token: an Int32 for an integer of at most nine digits (not -0), else StringToNumber of its
/// text, from the buffer or, past it, from a String of the input's bytes.
Parser.NumberValue(mut self, env: mut runtime.Env, text: []u8, long: bool, simple: bool, start: u64): word.Value {
    neg := text.Len() > 0 && text[0] == 0x2D
    from := if neg { 1 } else { 0 }
    digits := text.Len() - from
    if simple && !long && digits <= 9 && !(neg && text.Len() == 2 && text[1] == 0x30) {
        var x: i32 = 0
        for c in text[from..text.Len()] {
            x = x * 10 + i32(c - 0x30)
        }
        return word.BoxInt32(if neg { -x } else { x })
    }
    if !long {
        // The token's bytes are ASCII (digits, `-`, `.`, `e`, `+`), so always a `str`.
        t := str.From(text) else { "" }
        return value.FromNumber(num.StringToNumber(t))
    }
    s := self.Source(env, start, self.src.pos)
    return if word.IsSentinel(s) { s } else { runtime.ToNumber(env, s) }
}
