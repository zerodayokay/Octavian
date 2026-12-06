// Why: String builtins need a zero-arena string builder that avoids quadratic copying when assembling large or many-chunk results.
//
// What: Builder and NewBuilder (with Push, PushUnit, Flush, End, ReleaseTemps, and EncodeWtf8).
//
// How: Buffers up to ChunkCap bytes on the stack, flushes full chunks as flat Strings, merges equal-level subtrees as a balanced rope in frame temporaries, and preserves canonical WTF-8 boundaries.

import oct_heap.stack
import oct_heap.word
import runtime

/// The bytes one chunk gathers before it becomes a flat String (a target).
const ChunkCap: int = 2048

/// The rope's pending subtrees: a counter over at most 2^32 chunks.
const LevelCap: int = 32

/// A String being built over the native frame at `fp`. Push writes whole WTF-8 sequences, never splitting one, so
/// every chunk is canonical WTF-8.
export struct Builder {
    fp: u64
    buf: [ChunkCap]u8
    len: int
    /// The subtrees built so far, oldest first, in temporaries `t` 0 to depth - 1; `level[i]` is the log2 of subtree
    /// i's chunk count.
    t: ?runtime.Temps
    level: [LevelCap]u8
    depth: int
    /// A lone high surrogate's unit held back until the next unit shows whether it starts a pair (PushUnit).
    high: u16
    has_high: bool
}

/// An empty builder for the native frame at `fp`.
export NewBuilder(fp: u64): Builder {
    return Builder(fp: fp, buf: [0; ChunkCap], len: 0, t: none, level: [0; LevelCap], depth: 0, high: 0, has_high: false)
}

/// Appends WTF-8 bytes `b`, which hold whole sequences: True, or a sentinel.
export Builder.Push(mut self, env: mut runtime.Env, b: []u8): word.Value {
    var at := 0
    for at < b.Len() {
        if self.len == ChunkCap {
            r := self.Flush(env)
            if word.IsSentinel(r) {
                return r
            }
        }
        var n := b.Len() - at
        if n > ChunkCap - self.len {
            n = CutAtSequence(b, at, ChunkCap - self.len)
            if n == 0 {
                r := self.Flush(env)
                if word.IsSentinel(r) {
                    return r
                }
                continue
            }
        }
        for i in 0..n {
            self.buf[self.len + i] = b[at + i]
        }
        self.len += n
        at += n
    }
    return word.True
}

/// The longest prefix of b[at..] of at most `room` bytes that ends at a sequence boundary.
CutAtSequence(b: []u8, at: int, room: int): int {
    var n := room
    // A continuation byte (10xxxxxx) at the cut means the cut splits a sequence: step back to its lead.
    for n > 0 && (b[at + n] & 0xC0) == 0x80 {
        n -= 1
    }
    return n
}

/// Appends one code point (at most 0x10FFFF; a surrogate code point gives its three-byte WTF-8 form): True, or a
/// sentinel.
export Builder.PushCodePoint(mut self, env: mut runtime.Env, cp: u32): word.Value {
    r := self.FlushHigh(env)
    if word.IsSentinel(r) {
        return r
    }
    var seq: [4]u8 = [0; 4]
    n := EncodeWtf8(cp, mut seq)
    return self.Push(env, seq[0..n])
}

/// Appends one UTF-16 code unit: a high surrogate waits for the next unit, and with a low one makes the pair's
/// four-byte sequence, so the result is canonical WTF-8 wherever the units fall. True, or a sentinel.
export Builder.PushUnit(mut self, env: mut runtime.Env, u: u16): word.Value {
    if self.has_high && u >= 0xDC00 && u <= 0xDFFF {
        self.has_high = false
        cp := 0x10000 + ((u32(self.high) - 0xD800) << 10) + (u32(u) - 0xDC00)
        return self.PushCodePoint(env, cp)
    }
    r := self.FlushHigh(env)
    if word.IsSentinel(r) {
        return r
    }
    if u >= 0xD800 && u <= 0xDBFF {
        self.high = u
        self.has_high = true
        return word.True
    }
    return self.PushCodePoint(env, u32(u))
}

/// Writes a held-back high surrogate as a lone one: True, or a sentinel.
Builder.FlushHigh(mut self, env: mut runtime.Env): word.Value {
    if !self.has_high {
        return word.True
    }
    self.has_high = false
    var seq: [4]u8 = [0; 4]
    n := EncodeWtf8(u32(self.high), mut seq)
    return self.Push(env, seq[0..n])
}

/// The WTF-8 bytes of `cp` in `out`, and their count.
export EncodeWtf8(cp: u32, out: mut [4]u8): int {
    if cp < 0x80 {
        out[0] = Trunc[u8](cp)
        return 1
    }
    if cp < 0x800 {
        out[0] = Trunc[u8](0xC0 | (cp >> 6))
        out[1] = Trunc[u8](0x80 | (cp & 0x3F))
        return 2
    }
    if cp < 0x10000 {
        out[0] = Trunc[u8](0xE0 | (cp >> 12))
        out[1] = Trunc[u8](0x80 | ((cp >> 6) & 0x3F))
        out[2] = Trunc[u8](0x80 | (cp & 0x3F))
        return 3
    }
    out[0] = Trunc[u8](0xF0 | (cp >> 18))
    out[1] = Trunc[u8](0x80 | ((cp >> 12) & 0x3F))
    out[2] = Trunc[u8](0x80 | ((cp >> 6) & 0x3F))
    out[3] = Trunc[u8](0x80 | (cp & 0x3F))
    return 4
}

/// Appends the String in rooted cell `cell` of `src` (any form) as a subtree of its own, sharing its cells (no
/// copy): read only after the pending bytes are flushed, since a flush may collect. True, or a sentinel.
Builder.PushString(mut self, env: mut runtime.Env, src: &Rooted, cell: u64): word.Value {
    r := self.Settle(env)
    if word.IsSentinel(r) {
        return r
    }
    return self.Add(env, word.RefIndex(src.Load(&*env.vs, cell)), 0)
}

/// Appends units [from, to) of the String in rooted cell `cell` of `src` as a subtree of its own (a slice where rope limits
/// allows, no copy): the String is read only after the pending bytes are flushed. True, or a sentinel.
Builder.PushSlice(mut self, env: mut runtime.Env, src: &Rooted, cell: u64, from: u64, to: u64): word.Value {
    r := self.Settle(env)
    if word.IsSentinel(r) {
        return r
    }
    piece := env.s.Substring(word.RefIndex(src.Load(&*env.vs, cell)), from, to) else err {
        return StrFault(env, err)
    }
    return self.Add(env, piece, 0)
}

/// Before a String joins as a subtree: the held-back surrogate and the gathered bytes flushed, the temporaries
/// reserved. True, or a sentinel.
Builder.Settle(mut self, env: mut runtime.Env): word.Value {
    r := self.FlushHigh(env)
    if word.IsSentinel(r) {
        return r
    }
    f := self.Flush(env)
    if word.IsSentinel(f) {
        return f
    }
    return self.Reserved(env)
}

/// The subtrees' temporaries, reserved on first use: True, or a sentinel (runtime.Reserve's RangeError).
Builder.Reserved(mut self, env: mut runtime.Env): word.Value {
    if self.t.IsSome() {
        return word.True
    }
    t := runtime.Reserve(env, self.fp, 0, Cast[u64](LevelCap)) else {
        return word.Exc
    }
    self.t = some(t)
    return word.True
}

/// Turns the gathered bytes into a flat String and adds it to the rope: True, or a sentinel. The temporaries are
/// reserved first, so the new leaf crosses no collection point before Add takes it.
Builder.Flush(mut self, env: mut runtime.Env): word.Value {
    if self.len == 0 {
        return word.True
    }
    if word.IsSentinel(self.Reserved(env)) {
        return word.Exc
    }
    leaf := env.s.NewFlat(self.buf[0..self.len]) else err {
        return StrFault(env, err)
    }
    self.len = 0
    return self.Add(env, leaf, 0)
}

/// Adds subtree `t` of level `lv`, merging it with the newest subtree while their levels are equal: True, or a
/// sentinel. Each subtree is read from its temporary just before its Concat, and the subtree in hand is that Concat's
/// result (Concat's own allocation is its parameters' to survive).
Builder.Add(mut self, env: mut runtime.Env, t: u32, lv: u8): word.Value {
    var node := t
    var l := lv
    for self.depth > 0 && self.level[self.depth - 1] <= l {
        self.depth -= 1
        node = env.s.Concat(self.Subtree(&*env.vs, self.depth), node) else err {
            return StrFault(env, err)
        }
        l = self.level[self.depth] + 1
    }
    if self.depth == LevelCap {
        // Unreachable below 2^32 chunks; join everything so far rather than lose a piece.
        joined := self.Join(env, node)
        if word.IsSentinel(joined) {
            return joined
        }
        node = word.RefIndex(joined)
    }
    if bt := self.t {
        bt.Store(mut *env.vs, Cast[u64](self.depth), word.EncodeStringUnchecked(node))
    }
    self.level[self.depth] = l
    self.depth += 1
    return word.True
}

/// Pending subtree `i` (below depth) from its temporary.
Builder.Subtree(&self, vs: &stack.VmStack, i: int): u32 {
    if bt := self.t {
        return word.RefIndex(bt.Load(vs, Cast[u64](i)))
    }
    // Unreached: a subtree exists only after Reserved (Flush and PushString reserve before Add).
    return 0
}

/// The subtrees so far joined, then `last` after them: the String, or a sentinel.
Builder.Join(mut self, env: mut runtime.Env, last: u32): word.Value {
    var acc := last
    for self.depth > 0 {
        self.depth -= 1
        acc = env.s.Concat(self.Subtree(&*env.vs, self.depth), acc) else err {
            return StrFault(env, err)
        }
    }
    return StrWord(acc)
}

/// The String built when `r` is True (the empty String when nothing was pushed), else `r`, a sentinel.
export Builder.End(mut self, env: mut runtime.Env, r: word.Value): word.Value {
    return if word.IsSentinel(r) { r } else { self.Finish(env) }
}

/// Releases the builder's temporaries, if its first flush reserved them: every user writes `defer b.ReleaseTemps(env)` on
/// the line after NewBuilder. Here, not in End, so that no String word waits in a local across ReleaseTemps.
export Builder.ReleaseTemps(mut self, env: mut runtime.Env) {
    if t := self.t {
        runtime.Release(env, t)
        self.t = none
    }
}

/// The String built, or a sentinel.
Builder.Finish(mut self, env: mut runtime.Env): word.Value {
    h := self.FlushHigh(env)
    if word.IsSentinel(h) {
        return h
    }
    if self.depth == 0 {
        return NewString(env, self.buf[0..self.len])
    }
    f := self.Flush(env)
    if word.IsSentinel(f) {
        return f
    }
    self.depth -= 1
    last := self.Subtree(&*env.vs, self.depth)
    return self.Join(env, last)
}
