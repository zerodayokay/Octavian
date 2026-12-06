// Why: Generates bounded JSON value trees and expected parse-back models from raw fuzz bytes.
// What: Internal generator types and helpers (`Expect`, `Node`, `Gen`, `Generated`).
// How: Decodes fuzz bytes into bounded arrays, objects, primitives, and lone-surrogate strings while building a parallel expectation tree to verify round-tripping.

import builtins.array
import oct_heap.word
import oct_object.realm
import oct_object.value
import runtime

/// The deepest array or object nesting the generator makes.
const MaxDepth: u32 = 24

/// The most values one input makes: every value costs one byte at least, so an input of any length stays small.
const MaxNodes: u32 = 512

/// The most children of one array or object.
const MaxWidth: int = 8

/// The most code points of one generated String.
const MaxCodePoints: int = 24

/// What a model node expects the parsed-back value to be.
enum Expect {
    /// `null`: null itself, and NaN, the infinities and an undefined element, which serialize as `null`.
    Null
    /// The leaf `value`: a Boolean, a String, or a Number compared by value (-0 is modelled as +0).
    Leaf
    /// An array of the `count` children at `first` of the child list.
    Array
    /// An object whose member `key` of each of the `count` children at `first` holds that child.
    Object
}

/// One node of the model.
struct Node {
    expect: Expect
    value: word.Value
    key: word.Value
    first: u32
    count: u32
}

/// The generator: the input's bytes (0 past the end, so every input decodes to a finite value), the model, and
/// whether an allocation failed (the input then ends early).
struct Gen {
    data: []u8
    at: int
    budget: u32
    nodes: List[Node]
    kids: List[u32]
    failed: bool
}

/// A generator over `data`, its model in `a`.
NewGen(a: &Arena, data: []u8): Gen from a, data {
    return Gen(data: data, at: 0, budget: MaxNodes, nodes: List[Node].New(a), kids: List[u32].New(a), failed: false)
}

/// The next byte, 0 past the end.
Gen.Next(mut self): u8 {
    if self.at >= self.data.Len() {
        return 0
    }
    self.at += 1
    return self.data[self.at - 1]
}

/// The next `n` bytes (at most 8) as a little-endian integer.
Gen.Word(mut self, n: int): u64 {
    var w: u64 = 0
    for i in 0..n {
        w |= u64(self.Next()) << Trunc[u32](Cast[u64](8 * i))
    }
    return w
}

/// Adds a node; its index.
Gen.Add(mut self, expect: Expect, v: word.Value, first: u32, count: u32): u32 {
    n := Trunc[u32](Cast[u64](self.nodes.Len()))
    self.nodes.Push(Node(expect: expect, value: v, key: word.Undefined, first: first, count: count)) else {
        self.failed = true
    }
    return n
}

/// A generated value and its model node.
struct Generated {
    v: word.Value
    node: u32
}

/// A leaf whose parsed-back value is `v` itself.
Gen.Leaf(mut self, v: word.Value): Generated {
    if word.IsSentinel(v) {
        self.failed = true
    }
    return Generated(v: v, node: self.Add(Expect.Leaf, v, 0, 0))
}

/// `v`, which serializes as `null`.
Gen.AsNull(mut self, v: word.Value): Generated {
    return Generated(v: v, node: self.Add(Expect.Null, word.Null, 0, 0))
}

/// The next value at nesting `depth`: one byte picks its kind, and the kind reads what it needs.
Gen.Value(mut self, env: mut runtime.Env, depth: u32): Generated {
    if self.budget == 0 || self.failed {
        return self.AsNull(word.Null)
    }
    self.budget -= 1
    return match self.Next() % 13 {
        0 { self.AsNull(word.Null) }
        1 { self.Leaf(word.True) }
        2 { self.Leaf(word.False) }
        3 { self.Leaf(word.BoxInt32(i32(self.Next()) - 128)) }
        4 { self.Leaf(word.BoxInt32(Cast[i32](Cast[i64](self.Word(4)) - 0x8000_0000))) }
        5 { self.Number(f64.FromBits(self.Word(8))) }
        6 { self.Number(-0.0) }
        7 { self.Number(Specials[int(self.Next()) % Specials.Len()]) }
        8 { self.Leaf(self.Str(env)) }
        9 { self.Leaf(self.Key(env)) }
        10 { if depth < MaxDepth { self.Array(env, depth) } else { self.AsNull(word.Null) } }
        11 { if depth < MaxDepth { self.Object(env, depth) } else { self.AsNull(word.Null) } }
        _ { self.AsNull(word.Undefined) }
    }
}

/// Numbers whose text is an edge of Number::toString or of the parser's number path.
const Specials: [12]f64 = [
    0.0 / 0.0,
    1.0 / 0.0,
    -1.0 / 0.0,
    5e-324,
    1.7976931348623157e308,
    0.1,
    1e21,
    1e-7,
    9007199254740993.0,
    -2147483648.0,
    2147483648.0,
    123.456,
]

/// Number `x`: NaN and the infinities serialize as `null`, -0 as `0` (25.5.2.2 SerializeJSONProperty step 9).
Gen.Number(mut self, x: f64): Generated {
    v := word.Box(x)
    if x != x || x - x != 0.0 {
        return self.AsNull(v)
    }
    return self.Leaf(v)
}

/// An array of up to MaxWidth values; an undefined element serializes as `null`.
Gen.Array(mut self, env: mut runtime.Env, depth: u32): Generated {
    arr := array.NewArray(env, 0)
    if word.IsSentinel(arr) {
        self.failed = true
        return self.AsNull(word.Null)
    }
    n := int(self.Next()) % (MaxWidth + 1)
    var kids: [MaxWidth]u32 = [0; MaxWidth]
    for i in 0..n {
        e := self.Value(env, depth + 1)
        kids[i] = e.node
        if word.IsSentinel(array.StoreElement(env, word.RefIndex(arr), Trunc[u32](Cast[u64](i)), e.v)) {
            self.failed = true
        }
    }
    return Generated(v: arr, node: self.Container(Expect.Array, arr, kids[0..n]))
}

/// A plain object of up to MaxWidth members; an undefined member is left out of the text, and so of the model, and a
/// key repeated within the object is skipped (the parser's last-wins rule has its own tests).
Gen.Object(mut self, env: mut runtime.Env, depth: u32): Generated {
    o := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(o) {
        self.failed = true
        return self.AsNull(word.Null)
    }
    n := int(self.Next()) % (MaxWidth + 1)
    var kids: [MaxWidth]u32 = [0; MaxWidth]
    var keys: [MaxWidth]word.Value = [word.Undefined; MaxWidth]
    var kept := 0
    for i in 0..n {
        k := self.Key(env)
        e := self.Value(env, depth + 1)
        if self.failed || Repeats(env, keys[0..i], k) {
            continue
        }
        keys[i] = k
        if word.IsSentinel(runtime.GenericDefineKeyed(env, o, k, e.v)) {
            self.failed = true
            continue
        }
        if !word.IsUndefined(e.v) {
            self.nodes[Cast[int](e.node)].key = k
            kids[kept] = e.node
            kept += 1
        }
    }
    return Generated(v: o, node: self.Container(Expect.Object, o, kids[0..kept]))
}

/// True when String `k` is one of `keys`.
Repeats(env: mut runtime.Env, keys: []word.Value, k: word.Value): bool {
    for prev in keys {
        if word.IsString(prev) && runtime.SameValueZero(env, prev, k) == word.True {
            return true
        }
    }
    return false
}

/// A container node over children `kids`, appended to the child list.
Gen.Container(mut self, expect: Expect, v: word.Value, kids: []u32): u32 {
    first := Trunc[u32](Cast[u64](self.kids.Len()))
    for k in kids {
        self.kids.Push(k) else {
            self.failed = true
        }
    }
    return self.Add(expect, v, first, Trunc[u32](Cast[u64](kids.Len())))
}

/// A member key: an index-like decimal (an element key, ordered before the others), `__proto__` (an own data
/// property, never the prototype), or a generated String.
Gen.Key(mut self, env: mut runtime.Env): word.Value {
    b := self.Next()
    if b % 8 == 0 {
        var digits: [3]u8 = [0; 3]
        return Fresh(self, array.NewString(env, Decimal(self.Next(), mut digits)))
    }
    if b % 8 == 4 {
        return Fresh(self, array.AtomString(env, "__proto__"))
    }
    return self.Str(env)
}

/// `w`, recording a failed allocation.
Fresh(g: mut Gen, w: word.Value): word.Value {
    if word.IsSentinel(w) {
        g.failed = true
    }
    return w
}

/// The decimal digits of `n` in `out`.
Decimal(n: u8, out: mut [3]u8): []u8 from out {
    if n >= 100 {
        out[0] = 0x30 + n / 100
        out[1] = 0x30 + n / 10 % 10
        out[2] = 0x30 + n % 10
        return out[0..3]
    }
    if n >= 10 {
        out[0] = 0x30 + n / 10
        out[1] = 0x30 + n % 10
        return out[0..2]
    }
    out[0] = 0x30 + n
    return out[0..1]
}

/// A String of up to MaxCodePoints code points, as canonical WTF-8: a low surrogate right after a high one
/// would join it into a pair, so it is replaced by `~`.
Gen.Str(mut self, env: mut runtime.Env): word.Value {
    var buf: [4 * MaxCodePoints]u8 = [0; 4 * MaxCodePoints]
    var len := 0
    var after_high := false
    n := int(self.Next()) % (MaxCodePoints + 1)
    for _ in 0..n {
        var cp := self.CodePoint()
        if after_high && cp >= 0xDC00 && cp <= 0xDFFF {
            cp = 0x7E
        }
        after_high = cp >= 0xD800 && cp <= 0xDBFF
        len += Wtf8(cp, mut buf[len..len + 4])
    }
    return Fresh(self, array.NewString(env, buf[0..len]))
}

/// One code point: a control, a quote or backslash, printable ASCII, a two- or three-byte character, a lone
/// surrogate (either half), or an astral character.
Gen.CodePoint(mut self): u32 {
    b := self.Next()
    hi := u32(b >> 3)
    return match b % 8 {
        0 { hi }
        1 { if hi % 2 == 0 { 0x22 } else { 0x5C } }
        2 { 0x20 + hi }
        3 { 0x40 + hi }
        4 { 0x80 + u32(self.Next()) }
        5 { 0x800 + (u32(self.Next()) << 4) }
        6 { 0xD800 + (u32(self.Next()) << 3) }
        _ { 0x10000 + (u32(self.Next()) << 12) + hi }
    }
}

/// Code point `cp` as (generalized) UTF-8 in `out`; its length.
Wtf8(cp: u32, out: mut []u8): int {
    if cp < 0x80 {
        out[0] = Trunc[u8](cp)
        return 1
    }
    if cp < 0x800 {
        out[0] = Trunc[u8](0xC0 | cp >> 6)
        out[1] = Trunc[u8](0x80 | cp & 0x3F)
        return 2
    }
    if cp < 0x10000 {
        out[0] = Trunc[u8](0xE0 | cp >> 12)
        out[1] = Trunc[u8](0x80 | cp >> 6 & 0x3F)
        out[2] = Trunc[u8](0x80 | cp & 0x3F)
        return 3
    }
    out[0] = Trunc[u8](0xF0 | cp >> 18)
    out[1] = Trunc[u8](0x80 | cp >> 12 & 0x3F)
    out[2] = Trunc[u8](0x80 | cp >> 6 & 0x3F)
    out[3] = Trunc[u8](0x80 | cp & 0x3F)
    return 4
}

/// True when `back`, a value JSON.parse made, is what model node `n` at nesting `depth` expects (a node is never
/// deeper than MaxDepth, which bounds the recursion).
Gen.Matches(&self, env: mut runtime.Env, n: u32, back: word.Value, depth: u32): bool {
    if depth > MaxDepth {
        return false
    }
    node := self.nodes.Items()[Cast[int](n)]
    return match node.expect {
        Expect.Null { back == word.Null }
        Expect.Leaf { SameLeaf(env, node.value, back) }
        Expect.Array { self.ArrayMatches(env, node, back, depth) }
        Expect.Object { self.ObjectMatches(env, node, back, depth) }
    }
}

/// True when leaf `back` is `want`: Numbers by value and never -0 (the text of -0 is `0`), others by SameValueZero.
SameLeaf(env: mut runtime.Env, want: word.Value, back: word.Value): bool {
    if word.IsNumber(want) {
        return word.IsNumber(back) && value.NumberValue(back) == value.NumberValue(want) && !value.IsNegZero(back)
    }
    return runtime.SameValueZero(env, want, back) == word.True
}

/// True when `back` is an array of node's length whose elements match its children.
Gen.ArrayMatches(&self, env: mut runtime.Env, node: Node, back: word.Value, depth: u32): bool {
    if !word.IsObject(back) || !array.IsArray(env, back) {
        return false
    }
    len := array.LengthOf(env, back) else {
        return false
    }
    if len != u64(node.count) {
        return false
    }
    for i in 0..node.count {
        if !self.Matches(env, self.kids.Items()[Cast[int](node.first + i)], array.GetIndex(env, back, u64(i)), depth + 1) {
            return false
        }
    }
    return true
}

/// True when `back` is a non-array object whose member at each child's key matches that child (extra members are
/// left to the round trip's text comparison).
Gen.ObjectMatches(&self, env: mut runtime.Env, node: Node, back: word.Value, depth: u32): bool {
    if !word.IsObject(back) || array.IsArray(env, back) {
        return false
    }
    for i in 0..node.count {
        kid := self.kids.Items()[Cast[int](node.first + i)]
        key := self.nodes.Items()[Cast[int](kid)].key
        if !self.Matches(env, kid, runtime.GenericGetKeyed(env, back, key), depth + 1) {
            return false
        }
    }
    return true
}
