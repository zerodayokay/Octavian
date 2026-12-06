// Why: Multi-pass delta-debugging and syntax-directed reducer over tokenized JavaScript source.
// What: `Reduced`, `Oracle`, `Reduce`, `Pass`, `StatementPass`, `EditPass`, `Collect`, `Apply`, `DropBlankLines`, `Accept`, and `Hash`.
// How: Alternates binary-splitting statement deletion (Zeller & Hildebrandt 2002) with element/operand/paren/literal passes, deduplicating candidates by 64-bit hash.

import std.simd

/// What a reduction found.
plain view struct Reduced {
    /// The smallest program whose verdict is the original's.
    program: []u8
    /// How many candidates the oracle judged.
    runs: int
}

/// The reduction's state: the best program so far, the verdict to keep,
/// the hashes of the texts judged and found wanting, and the oracle runs.
view struct State {
    best: []u8
    target: []u8
    rejected: Map[u64, bool]
    runs: int
    max_runs: int
}

/// Reduce shrinks program while o's verdict stays target, the verdict o
/// gave the original (its caller judged it, so it is not judged twice),
/// judging at most max_runs candidates. The oracle's own failure stops it.
/// O(max_runs) oracle runs; allocates each kept program in a and the
/// candidates in arenas from h, freed before it returns.
Reduce[O: Oracle](a: &Arena, h: &Heap, io: Io, o: mut O, program: []u8, target: []u8, max_runs: int): OracleError!Reduced from a, target {
    var scratch := try Arena.New(h)
    defer scratch.Free()
    var st := State(best: try Join(a, [program][..]), target: target, rejected: Map[u64, bool].New(a), runs: 0, max_runs: max_runs)
    for st.runs < st.max_runs {
        var progress := try StatementPass(a, h, io, mut st, o)
        for pass in [Pass.Elements, Pass.Operands, Pass.Unwrap, Pass.Literals] {
            if try EditPass(a, h, io, mut st, o, pass) {
                progress = true
            }
        }
        if !progress {
            break
        }
    }
    if st.runs < st.max_runs {
        _ = try Accept(a, &scratch, io, mut st, o, try DropBlankLines(&scratch, st.best))
    }
    return Reduced(program: st.best, runs: st.runs)
}

/// The edit passes after statements.
enum Pass {
    Elements
    Operands
    Unwrap
    Literals
}

// StatementPass removes statements block by block: in block b, runs of
// size statements from i on, the size halving when no run of it goes.
StatementPass[O: Oracle](a: &Arena into st, h: &Heap, io: Io, st: mut State, o: mut O): OracleError!bool {
    var round := try Arena.New(h)
    defer round.Free()
    var scratch := try Arena.New(h)
    defer scratch.Free()
    var progress := false
    var b := 0
    var size := -1
    var i := 0
    for st.runs < st.max_runs {
        round.Reset()
        scratch.Reset()
        toks := try Lex(&round, st.best)
        bodies := try Bodies(&round, st.best, toks)
        if b >= bodies.Len() {
            break
        }
        units := try Units(&round, st.best, toks, bodies[b])
        if size < 0 {
            size = units.Len()
            i = 0
        }
        if size == 0 {
            b += 1
            size = -1
            continue
        }
        if i >= units.Len() {
            size /= 2
            i = 0
            continue
        }
        hi := if i + size < units.Len() { i + size } else { units.Len() }
        cand := try Apply(&scratch, st.best, Removal(st.best, toks, units[i].lo, units[hi - 1].hi))
        if try Accept(a, &scratch, io, st, o, cand) {
            progress = true
        } else {
            i += size
        }
    }
    return progress
}

// EditPass walks pass's candidates in order and makes each one the oracle
// accepts. After an accepted edit the candidates are gathered again from
// the new text and the walk goes on from the same index, since the ones
// before it were just refused; Reduce's next round retries them.
EditPass[O: Oracle](a: &Arena into st, h: &Heap, io: Io, st: mut State, o: mut O, pass: Pass): OracleError!bool {
    var round := try Arena.New(h)
    defer round.Free()
    var scratch := try Arena.New(h)
    defer scratch.Free()
    var progress := false
    var next := 0
    for st.runs < st.max_runs {
        round.Reset()
        toks := try Lex(&round, st.best)
        var edits := List[Edit].New(&round)
        try Collect(&round, st.best, toks, pass, mut edits)
        var accepted := false
        for next < edits.Len() && st.runs < st.max_runs {
            scratch.Reset()
            cand := try Apply(&scratch, st.best, edits[next])
            if try Accept(a, &scratch, io, st, o, cand) {
                accepted = true
                break
            }
            next += 1
        }
        if !accepted {
            break
        }
        progress = true
    }
    return progress
}

// Collect gathers pass's candidate edits over text.
Collect(a: &Arena, text: []u8, toks: []Tok, pass: Pass, out: mut List[Edit]): OutOfMemory!void {
    match pass {
        .Elements {
            for e in try Elements(a, text, toks) {
                try out.Push(ElementRemoval(text, toks, e))
            }
        }
        .Operands {
            for e in try Elements(a, text, toks) {
                try OperandEdits(text, toks, e, out)
            }
            for body in try Bodies(a, text, toks) {
                for u in try Units(a, text, toks, body) {
                    try OperandEdits(text, toks, Rhs(text, toks, u), out)
                }
            }
        }
        .Unwrap { try Unwraps(text, toks, out) }
        .Literals { try Literals(text, toks, out) }
    }
}

// Rhs is a statement's part after its first `=` at its own depth, without
// its `;`: where an assignment's or a declaration's value is.
Rhs(text: []u8, toks: []Tok, u: Span): Span {
    var k := u.lo
    for k < u.hi {
        if toks[k].pair > k {
            k = toks[k].pair + 1
            continue
        }
        if Is(text, toks, k, "=") {
            hi := if u.hi > k + 1 && Is(text, toks, u.hi - 1, ";") { u.hi - 1 } else { u.hi }
            return Span(lo: k + 1, hi: hi)
        }
        k += 1
    }
    return Span(lo: u.lo, hi: u.lo)
}

// Apply is text with e made, in a.
Apply(a: &Arena, text: []u8, e: Edit): OutOfMemory![]u8 from a {
    lit: []u8 = match e.lit {
        .None { b"" }
        .Zero { b"0" }
        .Empty { b"\"\"" }
    }
    return try Join(a, [text[..e.start], lit, text[e.keep_lo..e.keep_hi], text[e.end..]][..])
}

// Join is parts one after another, in a: one allocation and one block
// copy per part.
Join(a: &Arena, parts: [][]u8): OutOfMemory![]u8 from a {
    var n := 0
    for p in parts {
        n += p.Len()
    }
    out := try a.Slice[u8](n)
    var at := 0
    for p in parts {
        (mut out[at..at + p.Len()]).CopyFrom(p)
        at += p.Len()
    }
    return out[..]
}

// DropBlankLines is text without its lines of spaces only.
DropBlankLines(a: &Arena, text: []u8): OutOfMemory![]u8 from a {
    var out := List[u8].New(a)
    var start := 0
    for i in 0..text.Len() + 1 {
        if i < text.Len() && text[i] != 0xA {
            continue
        }
        line := text[start..i]
        var blank := true
        for c in line {
            if c != 0x20 && c != 0x9 && c != 0xD {
                blank = false
                break
            }
        }
        if !blank {
            for c in line {
                try out.Push(c)
            }
            if i < text.Len() {
                try out.Push(0xA)
            }
        }
        start = i + 1
    }
    return out.Done()[..]
}

// Accept judges cand: when its verdict is the target's, it becomes the
// best program, copied into a.
Accept[O: Oracle](a: &Arena into st, scratch: &Arena, io: Io, st: mut State, o: mut O, cand: []u8): OracleError!bool {
    h := Hash(cand)
    if st.rejected.Get(&h).IsSome() || cand.Len() >= st.best.Len() {
        return false
    }
    st.runs += 1
    verdict := try o.Verdict(scratch, io, cand)
    if !simd.Equal(verdict, st.target) {
        try st.rejected.Set(h, true)
        return false
    }
    st.best = try Join(a, [cand][..])
    return true
}

// Hash is FNV-1a 64 over bs.
Hash(bs: []u8): u64 {
    var h: u64 = 0xCBF29CE484222325
    for b in bs {
        h = (h ^ u64(b)) *% 0x100000001B3
    }
    return h
}
