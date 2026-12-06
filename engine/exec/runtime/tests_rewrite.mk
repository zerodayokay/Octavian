// Why: runtime rooting tests need a deterministic way to relocate heap words inside
// scanned VM-stack frames between native/runtime steps to catch unrooted locals.
// What: RewriteRoots, RewriteInstances, and RewriteStrings.
// How: walks every scanned cell of active VmStack frames and replaces matching value words,
// instance types, or string byte lengths with a fresh target word.

import oct_heap.stack
import oct_heap.word

/// What a rewrite moves: one word, every object of an instance type, or every String of a byte length.
enum RootMatch {
    Word(w: word.Value)
    Instance(itype: u16)
    StrBytes(n: u64)
}

/// Rewrites `from` to `to` in every scanned cell of the `js_depth` frames on the VM stack, from `lumen_fp` down
/// through cell 0; the number of cells rewritten.
export RewriteRoots(env: mut Env, from: word.Value, to: word.Value): u64 {
    return Rewrite(env, RootMatch.Word(w: from), to)
}

/// Rewrites to `to` every scanned cell holding an object of instance type `itype` (cell.Instance*) other than `to`,
/// as RewriteRoots does: for a value the native makes and the test cannot name.
export RewriteInstances(env: mut Env, itype: u16, to: word.Value): u64 {
    return Rewrite(env, RootMatch.Instance(itype: itype), to)
}

/// Rewrites to `to` every scanned cell holding a String of exactly `bytes` bytes other than `to`, as RewriteRoots
/// does: for a piece a builder makes (a flushed chunk) that the test cannot name.
export RewriteStrings(env: mut Env, bytes: u64, to: word.Value): u64 {
    return Rewrite(env, RootMatch.StrBytes(n: bytes), to)
}

/// A root visitor that visits nothing but the walk's counts: Rewrite checks with it that the production walk
/// (stack.WalkRoots) accepts the stack and traces the same cells its own walk rewrites.
struct Census {}

impl stack.RootVisitor for Census {
    VmCells(mut self, vs: mut stack.VmStack, lo: u64, hi: u64) {
        _ = vs
        _ = lo
        _ = hi
    }
}

/// The rewriters' one walk: every scanned cell `m` matches becomes `to`; the number of cells rewritten, 0 (none
/// counted) when stack.WalkRoots refuses the stack, or traces another number of cells than this walk did, which a test
/// then sees as no move.
Rewrite(env: mut Env, m: RootMatch, to: word.Value): u64 {
    var census := Census()
    counts := stack.WalkRoots(&*env.s.agent_cx, mut *env.vs, &*env.code, mut census) else {
        return 0
    }
    var cells: u64 = 0
    var n: u64 = 0
    var fp := env.s.agent_cx.lumen_fp
    for _ in 0..env.s.agent_cx.js_depth {
        sr := stack.ComputeScanRange(&*env.vs, fp, &*env.code)
        cells += sr.TracedCount()
        for c in sr.first_cell..sr.end_cell {
            w := env.vs.ReadFrameCell(fp, c)
            if w != to && Matches(env, m, w) {
                env.vs.WriteFrameCell(fp, c, to)
                n += 1
            }
        }
        fp = env.vs.ReadFrameCell(fp, stack.CellCallerVmSp)
    }
    return if cells == counts.cells { n } else { 0 }
}

/// True when cell word `v` is what `m` moves.
Matches(env: mut Env, m: RootMatch, v: word.Value): bool {
    return match m {
        RootMatch.Word(w) { v == w }
        RootMatch.Instance(itype) { word.IsObject(v) && InstanceTypeIn(env, v) == itype }
        RootMatch.StrBytes(n) { word.IsString(v) && u64(env.s.Cells().ByteLen(word.RefIndex(v))) == n }
    }
}

/// The instance type of object `o`: one shape read.
InstanceTypeIn(env: mut Env, o: word.Value): u16 {
    var h := HeapOf(mut *env.s)
    return env.ss.GetShape(h.ShapeId(word.RefIndex(o))).instance_type
}
