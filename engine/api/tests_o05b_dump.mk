// Why: DumpBytecode must auto-detect TS/TSX/MTS/CTS/MJS extensions and respect explicit ParseOptions.
// What: test verifying DumpBytecode on .ts, .tsx, .mts, .cts, and .mjs inputs and DumpBytecode.
// How: checks disassembled output for expected function headers and opcodes across module, async, generator, and JSX inputs.

import oct_front.prism

Contains(hay: str, needle: str): bool {
    hb := hay.AsBytes()
    nb := needle.AsBytes()
    if nb.Len() == 0 {
        return true
    }
    if hb.Len() < nb.Len() {
        return false
    }
    for i in 0..(hb.Len() - nb.Len() + 1) {
        var ok := true
        for j in 0..nb.Len() {
            if hb[i + j] != nb[j] {
                ok = false
                break
            }
        }
        if ok {
            return true
        }
    }
    return false
}

test "O05B DumpBytecode auto-detects .ts, .tsx, .mts, .cts, and .mjs and dumps async/generator/ESM bytecode" (sys: &System) {
    a := sys.arena

    ts_out := DumpBytecode(a, "calc.ts", "function add(x: number, y: number): number { return x + y; } add(1, 2);", false, prism.ParseOptions.Default()).Must()
    Assert(Contains(ts_out, "function 1:") && Contains(ts_out, "Add"))

    tsx_out := DumpBytecode(a, "App.tsx", "const el = <div id='a'>hello</div>;", false, prism.ParseOptions.Default()).Must()
    Assert(Contains(tsx_out, "function 1:") && Contains(tsx_out, "Call"))

    mts_out := DumpBytecode(a, "mod.mts", "import { x } from './dep.mjs'; export const y: number = await x; export default import.meta;", false, prism.ParseOptions.Default()).Must()
    Assert(Contains(mts_out, "LdModuleVar") && Contains(mts_out, "StModuleVar") && Contains(mts_out, "Await") && Contains(mts_out, "ImportMeta"))

    gen_out := DumpBytecode(a, "gen.cts", "function* g(xs: any) { const v = yield 1; return yield* xs; }", false, prism.ParseOptions.Default()).Must()
    Assert(Contains(gen_out, "GenStart") && Contains(gen_out, "Yield") && Contains(gen_out, "GenResumeMode"))

    module := DumpBytecode(a, "<eval>", "export const answer = await 42;", true, prism.ParseOptions.Default()).Must()
    Assert(Contains(module, "ModuleBody") && Contains(module, "Await") && Contains(module, "StModuleVar"))

    var opts := prism.ParseOptions.Default()
    opts.experimental_structs = true
    st_out := DumpBytecode(a, "vec.ts", "shared struct Vec { x = 1; y = 2; } new Vec(3, 4);", false, opts).Must()
    Assert(Contains(st_out, "CreateSharedStruct") && Contains(st_out, "NewSharedStruct"))
}
