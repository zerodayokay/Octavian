// Why: Short CLI runs cannot expose compiler storage retained across evaluations.
// What: Repeated source, LUMA or rejected TypeScript requests in a single agent.
// How: Check each completion, retain one closure, exercise it after GC and
// verify the agent heap before reporting a checksum.

import oct_heap.word
import octavian
import std.proc

const Requests: int = 1_024
const Answer: i32 = 42
const Query = """
    (() => {
        const order = { price: 7, units: 6 };
        return order.price * order.units;
    })()
"""
const Invalid = """
    const order: { price: number, units: number } = { price: 7, units: 6 };
    export function total(o: typeof order) { return o.price * o.units; }
    const invalid: number = ;
"""

view struct Context {
    arena: &Arena
    mode: str
    bytes: []u8
    checksum: i64
    ok: bool
}

Exercise(w: mut octavian.Inside, ctx: mut Context) {
    _ = w.Eval("saved.js", "globalThis.saved = ((n) => () => n)(42)") else { return }
    for _ in 0..Requests {
        if ctx.mode == "syntax" {
            _ = w.Eval("broken.ts", Invalid) else err {
                if octavian.FailureOf(err) != octavian.Failure.ThrewParse { return }
                _ = w.TakeException()
                ctx.checksum += 1
                continue
            }
            return
        }
        result := if ctx.mode == "source" {
            w.Eval("order.js", Query) else { return }
        } else {
            w.EvalLuma(ctx.bytes) else { return }
        }
        if !word.IsInt32(result) || word.UnboxInt32(result) != Answer {
            return
        }
        ctx.checksum += i64(word.UnboxInt32(result))
    }
    kept := w.Eval("after.js", "$262.gc(); saved()") else { return }
    if !word.IsInt32(kept) || word.UnboxInt32(kept) != Answer {
        return
    }
    ctx.ok = (w.VerifyHeap() else { return }) == 0
}

RunBench(e: mut octavian.Engine, sc: &Scope, ctx: mut Context into sc) {
    a := ctx.arena
    var cl := e.NewCluster(a, octavian.ClusterOptions.Default()) else { return }
    _ = cl.Enter(&*e, a, none, ctx, Exercise) else { ctx.ok = false }
    cl.Close(e)
}

/// Run a single, checked workload. Invalid modes and failed probes exit nonzero.
export Main(sys: &System) {
    if sys.args.Len() != 2 { proc.Exit(2) }
    mode := sys.args[1]
    if mode != "source" && mode != "luma" && mode != "syntax" { proc.Exit(2) }
    bytes := octavian.CompileToLuma(sys.arena, "order.js", Query, false, octavian.JsxOptions.Default()) else { proc.Exit(1) }
    var ctx := Context(arena: sys.arena, mode: mode, bytes: bytes, checksum: 0, ok: false)
    octavian.Run[mut Context](sys.arena, sys.io, octavian.Options.Default(), mut ctx, RunBench) else { proc.Exit(1) }
    if !ctx.ok { proc.Exit(1) }
    sys.Print("{mode} {count} {sum}\n", (mode: mode, count: Requests, sum: ctx.checksum)) else { proc.Exit(1) }
}
