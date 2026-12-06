// Why: Accumulates string pieces for `Array.prototype.join` and `JSON.stringify` in O(total bytes) time without left-deep rope re-flattening.
// What: `BuilderCells`, `Builder`, `NewRootedBuilder`, `Builder.Bytes`, `Builder.Ascii`, `Builder.Str`, `Builder.Finish`.
// How: Buffers short UTF-8/WTF-8 chunks on the native stack before flushing to flat strings, rejoins split surrogate pairs across chunk boundaries, and merges flushes and long strings through a 40-level binary-counter balanced rope rooted in `runtime.Temps`.

import oct_heap.stack
import oct_heap.word
import oct_object.string
import runtime

/// The chunk's bytes: each flush makes one flat String of at most this many bytes.
const ChunkBytes: int = 2048

/// A String longer than this many bytes joins the rope whole rather than being copied into the chunk.
const CopyMaxBytes: u64 = 512

/// The binary counter's levels: 2^40 chunks far exceeds the maximum String length.
const Levels: int = 40

/// The temporaries a rooted builder takes from `base`: the String Str has in hand (PieceIn), the carry of a push or
/// finish (PieceCarry), then one per rope level.
export const BuilderCells: u64 = 2 + 40

/// The rooted builder's cells for the String in hand across a flush, and for a concatenation's carry.
const PieceIn: u64 = 0
const PieceCarry: u64 = 1

/// The builder: the chunk, its fill, and the rope levels in temporaries `base + 2 ...` of `t` (`undefined` for an
/// empty level).
export struct Builder {
    buf: [ChunkBytes]u8
    n: int
    t: runtime.Temps
    base: u64
}

/// An empty builder whose pieces live in BuilderCells temporaries of `t` from `base`, all `undefined`: the native's
/// own reservation, keeping temporary reservations LIFO.
export NewRootedBuilder(t: &runtime.Temps, base: u64): Builder {
    return Builder(buf: [0; ChunkBytes], n: 0, t: *t, base: base)
}

/// The String at rope level `i` (0 for none), read from the VM stack `vs`.
Builder.Level(&self, vs: &stack.VmStack, i: int): u32 {
    w := self.t.Load(vs, self.base +% 2 +% Cast[u64](i))
    return if word.IsString(w) { word.RefIndex(w) } else { 0 }
}

/// Sets rope level `i` to String `s` (0 to empty it).
Builder.SetLevel(&self, vs: mut stack.VmStack, i: int, s: u32) {
    self.t.Store(vs, self.base +% 2 +% Cast[u64](i), if s == 0 { word.Undefined } else { word.EncodeStringUnchecked(s) })
}

/// Roots String `s` in piece cell `at` (PieceIn, PieceCarry) across an allocation.
Builder.Hold(&self, vs: mut stack.VmStack, at: u64, s: u32) {
    self.t.Store(vs, self.base +% at, word.EncodeStringUnchecked(s))
}

/// The String in piece cell `at`, read from its temporary (where a moving collection rewrote it); `s` if the cell
/// holds no String, which Hold rules out.
Builder.Held(&self, vs: &stack.VmStack, at: u64, s: u32): u32 {
    w := self.t.Load(vs, self.base +% at)
    return if word.IsString(w) { word.RefIndex(w) } else { s }
}

/// Appends WTF-8 bytes `b` (whole sequences): `word.True`, or a sentinel when a flush fails.
export Builder.Bytes(mut self, env: mut runtime.Env, b: []u8): word.Value {
    var rest := b
    if self.n >= 3 && string.StartsWithLow(rest) && string.EndsWithHigh(self.buf[self.n - 3..self.n]) {
        // When a lone high surrogate meets a lone low surrogate, their four-byte UTF-8 pair replaces the six WTF-8 bytes.
        var four: [4]u8 = [0; 4]
        string.JoinPair(self.buf[self.n - 3..self.n], rest[0..3], mut four[0..4])
        self.n -= 3
        rest = rest[3..rest.Len()]
        r := self.Bytes(env, four[0..4])
        if word.IsSentinel(r) {
            return r
        }
    }
    for rest.Len() > 0 {
        room := ChunkBytes - self.n
        if room == 0 {
            r := self.Flush(env)
            if word.IsSentinel(r) {
                return r
            }
            continue
        }
        var take := if rest.Len() < room { rest.Len() } else { room }
        // A cut falls on a sequence's first byte, so each chunk is valid WTF-8 on its own.
        for take < rest.Len() && take > 0 && (rest[take] & 0xC0) == 0x80 {
            take -= 1
        }
        if take == 0 {
            r := self.Flush(env)
            if word.IsSentinel(r) {
                return r
            }
            continue
        }
        for i in 0..take {
            self.buf[self.n + i] = rest[i]
        }
        self.n += take
        rest = rest[take..rest.Len()]
    }
    return word.True
}

/// Appends ASCII text `s`.
export Builder.Ascii(mut self, env: mut runtime.Env, s: str): word.Value {
    return self.Bytes(env, s.AsBytes())
}

/// Appends String `w`: a long one joins the rope whole (held in its temporary across the flush), a short one is
/// copied into a stack buffer before anything allocates, then into the chunk.
export Builder.Str(mut self, env: mut runtime.Env, w: word.Value): word.Value {
    idx := env.s.Cells().Unthin(word.RefIndex(w))
    if u64(env.s.Cells().ByteLen(idx)) > CopyMaxBytes {
        self.Hold(mut *env.vs, PieceIn, idx)
        r := self.Flush(env)
        if word.IsSentinel(r) {
            return r
        }
        return self.Push(env, self.Held(&*env.vs, PieceIn, idx))
    }
    // The leaves are read whole first: a flush in Bytes allocates, which may move the String and its rope nodes.
    // Leaves join with no surrogate pair split between them (`Concat` preserves canonical WTF-8).
    var tmp: [512]u8 = [0; 512]
    var m := 0
    var leaves := string.NewLeaves(idx)
    for {
        span := leaves.Next(env.s.Cells()) else {
            break
        }
        // A short String's leaves fit the stack copy (at most CopyMaxBytes in all); a corrupt length is cut to the
        // buffer, never read past it (G1).
        k := if span.len < Cast[u64](512 - m) { Cast[int](span.len) } else { 512 - m }
        env.s.Cells().ReadBytes(span.idx, span.size, span.off, mut tmp[m..m + k])
        m += k
    }
    return self.Bytes(env, tmp[0..m])
}

/// Makes the chunk's bytes one flat String and pushes it onto the rope.
Builder.Flush(mut self, env: mut runtime.Env): word.Value {
    if self.n == 0 {
        return word.True
    }
    s := env.s.NewFlat(self.buf[0..self.n]) else err {
        return StringFault(env, err)
    }
    self.n = 0
    return self.Push(env, s)
}

/// Adds String `s` (the latest piece) to the binary counter: it carries up through each full level, joining after the
/// earlier piece that level holds. The carry is held in its temporary across each concatenation.
Builder.Push(mut self, env: mut runtime.Env, s: u32): word.Value {
    var carry := s
    for i in 0..Levels {
        lv := self.Level(&*env.vs, i)
        if lv == 0 {
            self.SetLevel(mut *env.vs, i, carry)
            return word.True
        }
        self.Hold(mut *env.vs, PieceCarry, carry)
        joined := env.s.Concat(lv, carry) else err {
            return StringFault(env, err)
        }
        carry = joined
        self.SetLevel(mut *env.vs, i, 0)
    }
    // Unreachable: 2^40 pieces exceed the maximum String length limit that `Concat` rejects first; returns an internal error.
    return runtime.InternalIn(env)
}

/// The built String: the chunk flushed, then the levels joined from the latest (level 0) to the earliest, the
/// accumulated String held in its temporary across each concatenation.
export Builder.Finish(mut self, env: mut runtime.Env): word.Value {
    r := self.Flush(env)
    if word.IsSentinel(r) {
        return r
    }
    var acc: u32 = 0
    for i in 0..Levels {
        piece := self.Level(&*env.vs, i)
        if piece == 0 {
            continue
        }
        if acc != 0 {
            self.Hold(mut *env.vs, PieceCarry, acc)
            joined := env.s.Concat(piece, acc) else err {
                return StringFault(env, err)
            }
            acc = joined
        } else {
            acc = piece
        }
    }
    if acc == 0 {
        return AtomString(env, "")
    }
    return word.EncodeStringUnchecked(acc)
}
