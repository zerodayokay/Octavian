// regression: a hot loop allocating nested object-literal call arguments must not drive Helios into an
// unbounded `SlackTracker`-settle exit -> free retire -> recompile storm (observed: 4,711 Helios compiles and 2,355
// deopts for 4,000 calls); repeated settle exits now spend a per-function budget and then count as Helios failures.

import oct_heap.word
import oct_jit.rt

const Vx18StormSrc: str = """
function j1(type, props) { return { type, props }; }
function run() {
  const rows = [];
  for (let i = 0; i < 200; i++) rows.push(j1("tr", { c: j1("td", { c: i }) }));
  return rows;
}
let last = null;
for (let k = 0; k < 4000; k++) last = run();
globalThis.__vx18 = last.length === 200 && last[199].props.c.props.c === 199 && last[0].type === "tr";
"""

/// Upper bounds far above the bounded behaviour (18 Helios compiles, 9 deopts) and far below the storm.
const Vx18MaxHeliosFns: int = 200
const Vx18MaxDeopts: u32 = 100

Vx18Body(w: mut Inside, p: mut &Probe) {
    if !rt.IsJsJitSupported() {
        p.That(true)
        return
    }
    p.That(TierSetMode(&w.env, rt.TierMode.Default))
    _ = w.Eval("vx18_storm.js", Vx18StormSrc) else {
        p.That(false)
        return
    }
    v := w.Eval("vx18_verify.js", "globalThis.__vx18 === true ? 1 : 0") else {
        p.That(false)
        return
    }
    p.That(word.IsInt32(v) && word.UnboxInt32(v) == 1)
    st := w.TierStats() else {
        p.That(false)
        return
    }
    p.That(st.helios_fns < Vx18MaxHeliosFns)
    p.That(st.exit_calls < Vx18MaxDeopts)
}

test "repeated SlackTracker settle exits cannot drive an unbounded Helios recompile storm" (sys: &System) {
    Assert(RunInside(sys, Vx18Body))
}
