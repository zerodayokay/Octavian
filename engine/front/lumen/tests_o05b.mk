// Why: verify bytecode generation for generators, async functions/generators, for-await, await-using,
// and ES modules.
//
// What: unit tests covering generator suspend bitmaps, async try wrappers, ES module
// imports/exports/TLA, and nested module function parameters.
//
// How: compiles generator, async, and module fixtures and inspects FunctionKind, suspend tables,
// module descriptors, and parameter registers.

import prism
import spectrum.ops

test "O05B generators: function*, methods, initial suspend, yield, yield*, and suspend bitmaps" (sys: &System) {
    a := sys.arena
    sink := try Compile(a, "function* g(a) { const x = yield a + 1; return yield* [x, 2]; }")
    rec := try RecordOf(a, &sink, 1)
    Assert(rec.kind == FunctionKind.Generator)
    Assert(try HasOp(&rec, ops.Op.GenStart))
    Assert(try HasOp(&rec, ops.Op.Yield))
    Assert(try HasOp(&rec, ops.Op.CheckIterResult))
    Assert(try HasOp(&rec, ops.Op.YieldResult))
    Assert(try HasOp(&rec, ops.Op.GenResumeMode))
    Assert(try HasOp(&rec, ops.Op.GetIterator))
    Assert(try HasOp(&rec, ops.Op.ThrowTypeError))
    // Initial suspend (row 0) + `yield a + 1` (row 1) + `yield*` delegation yield (row 2).
    Assert(rec.suspends.Len() == 3)
    for i in 0..rec.suspends.Len() {
        s := rec.suspends.Items()[i]
        Assert(s.live_bitmap_bits == rec.reg_count)
        Assert(s.resume_pc > s.suspend_pc)
        next_ins := DecodeInstruction(rec.code.Items(), s.resume_pc).Must()
        Assert(next_ins.op == ops.Op.GenResumeMode)
    }

    // Generator methods on object literals and classes compile as FunctionKind.Generator.
    msink := try Compile(a, "const o = { *m() { yield 1; } }; class C { *cm() { yield; } }")
    var gen_methods := 0
    for i in 0..msink.recs.Len() {
        r := try RecordOf(a, &msink, Trunc[u32](i + 1))
        if r.kind == FunctionKind.Generator {
            gen_methods += 1
            Assert(r.suspends.Len() == 2) // initial suspend + 1 yield
        }
    }
    Assert(gen_methods == 2)
}

test "O05B async: async function, arrow, method, async generator, for await, and await using" (sys: &System) {
    a := sys.arena
    sink := try Compile(a, "async function f(p, xs) { await using r = p; let s = 0; for await (const x of xs) { s += await x; } return s; }")
    f := try RecordOf(a, &sink, 1)
    Assert(f.kind == FunctionKind.Async)
    Assert(try HasOp(&f, ops.Op.GenStart))
    Assert(try HasOp(&f, ops.Op.Await))
    Assert(try HasOp(&f, ops.Op.GetAsyncIterator))
    Assert(try HasOp(&f, ops.Op.AsyncReturn))
    Assert(try HasOp(&f, ops.Op.AsyncThrow))
    Assert(try HasOp(&f, ops.Op.AddDisposable))
    Assert(try HasOp(&f, ops.Op.DisposeResources))
    Assert(f.suspends.Len() >= 3)
    Assert(f.handlers.Len() >= 2)

    // Async arrow + async method + async generator method.
    asink := try Compile(a, "const a = async x => await x; class C { async m() { return await 1; } async *ag(xs) { yield await 1; yield* xs; return await 2; } }")
    var saw_async_arrow := false
    var saw_async_method := false
    var saw_async_gen := false
    for i in 0..asink.recs.Len() {
        r := try RecordOf(a, &asink, Trunc[u32](i + 1))
        if r.kind == FunctionKind.AsyncArrow {
            saw_async_arrow = true
            Assert((try HasOp(&r, ops.Op.Await)) && (try HasOp(&r, ops.Op.AsyncReturn)) && (try HasOp(&r, ops.Op.AsyncThrow)))
        } else if r.kind == FunctionKind.Async {
            saw_async_method = true
            Assert((try HasOp(&r, ops.Op.Await)) && (try HasOp(&r, ops.Op.AsyncReturn)))
        } else if r.kind == FunctionKind.AsyncGenerator {
            saw_async_gen = true
            Assert((try HasOp(&r, ops.Op.GenStart)) && (try HasOp(&r, ops.Op.Yield)) && (try HasOp(&r, ops.Op.Await)))
            Assert((try HasOp(&r, ops.Op.GetAsyncIterator)) && (try HasOp(&r, ops.Op.AsyncReturn)) && (try HasOp(&r, ops.Op.AsyncThrow)))
        }
    }
    Assert(saw_async_arrow && saw_async_method && saw_async_gen)
}

test "O05B ES modules: imports, exports, re-exports, import.meta, dynamic import, TLA, and nested functions" (sys: &System) {
    a := sys.arena
    src := "import def, { a as b } from './dep.mjs' with { type: 'js' }; import * as ns from './ns.mjs'; import './side.mjs'; export let count = b; export const C = def; export function inc() { count += 1; return import.meta; } export { count as total }; export { x as y } from './re.mjs'; export * from './star.mjs'; export * as all from './all.mjs'; const loaded = await import('./dyn.mjs', { with: { type: 'json' } }); export default ns.k + loaded;"
    unit := prism.ParseModule(a, "app.mjs", src, prism.ParseOptions.Default()).Must()
    var sink := KeepSink(a: a, recs: List[List[u8]].New(a))
    cm := GenerateModule(a, &unit, mut sink).Must()
    Assert(cm.has_tla)
    Assert(cm.requests.Len() == 6)
    Assert(cm.imports.Len() == 3)
    Assert(cm.local_exports.Len() == 5) // count, C, inc, total, default
    Assert(cm.indirect_exports.Len() == 1)
    Assert(cm.star_exports.Len() == 2)
    Assert(cm.star_exports[0].as_atom == ImageNoAtom)
    Assert(cm.star_exports[1].as_atom != ImageNoAtom)
    Assert(cm.requests[0].attrs.Len() == 1)
    // Module bindings: def, b, ns, count, C, inc, loaded + synthetic *default* = 8 dense slots.
    Assert(cm.module_var_count == 8)
    Assert(cm.module_vars.Len() == 8)

    root := try RecordOf(a, &sink, cm.root_fn)
    Assert(root.kind == FunctionKind.Module)
    Assert(try HasOp(&root, ops.Op.LdModuleVar))
    Assert(try HasOp(&root, ops.Op.StModuleVar))
    Assert(try HasOp(&root, ops.Op.DynamicImport))
    Assert(try HasOp(&root, ops.Op.ModuleBody))
    Assert(try HasOp(&root, ops.Op.Await))
    Assert(root.suspends.Len() == 1)

    // Nested `inc` function inside module carries FlagInModule and accesses live bindings & import.meta.
    inc := try RecordOf(a, &sink, 1)
    Assert(inc.kind == FunctionKind.Normal)
    Assert((inc.flags & FlagInModule) != 0)
    Assert(try HasOp(&inc, ops.Op.LdModuleVar))
    Assert(try HasOp(&inc, ops.Op.StModuleVar))
    Assert(try HasOp(&inc, ops.Op.ImportMeta))

    // Anonymous `export default function() {}` and `export default class {}` also compile cleanly.
    for dsrc in [
        "export default function() { return 1; }",
        "export default function named() { return 2; }",
        "export default class { m() { return 3; } }",
        "export default class Named { m() { return 4; } }",
    ] {
        du := prism.ParseModule(a, "d.mjs", dsrc, prism.ParseOptions.Default()).Must()
        var dsink := KeepSink(a: a, recs: List[List[u8]].New(a))
        dcm := GenerateModule(a, &du, mut dsink).Must()
        Assert(dcm.local_exports.Len() == 1)
        Assert(dcm.module_var_count >= 1)
    }
}

test "O15A ES modules: export-function-only modules and child function/arrow parameter registers" (sys: &System) {
    a := sys.arena

    // Bug A: ES module with ONLY `export function` and zero `let`/`const`/`var` must compile cleanly,
    // including parameters, local bindings, and non-simple parameter lists.
    for src in [
        "export function zero() { return 42; }",
        "export function add(a, b) { return a + b; }",
        "export function calc(x, y) { const z = x + y; let w = z * 2; return w; }",
        "export function defParam(a = 1, b = a + 2) { var c = b + 3; return c; }",
    ] {
        u := prism.ParseModule(a, "fn_only.mjs", src, prism.ParseOptions.Default()).Must()
        var sink := KeepSink(a: a, recs: List[List[u8]].New(a))
        cm := GenerateModule(a, &u, mut sink).Must()
        Assert(cm.local_exports.Len() == 1)
        Assert(cm.module_var_count == 1)
        fn_rec := try RecordOf(a, &sink, 1)
        Assert((fn_rec.flags & FlagInModule) != 0)
        // None of these child functions reference any module variable; they must NOT emit LdModuleVar/StModuleVar.
        Assert(!(try HasOp(&fn_rec, ops.Op.LdModuleVar)))
        Assert(!(try HasOp(&fn_rec, ops.Op.StModuleVar)))
    }

    // Bug B: Child functions and arrows inside an ES module with top-level module bindings must read their own
    // parameter registers (r1, r2), NOT parent ModuleVar slots 0/1, while still reading true module bindings via LdModuleVar.
    mod_src := "export const m0 = 100; export const m1 = 200; export function add(a, b) { return a + b; } export const arr = (x, y) => x * y + m0; export function mk(a) { return (b) => a + b + m1; }"
    um := prism.ParseModule(a, "params.mjs", mod_src, prism.ParseOptions.Default()).Must()
    var msink := KeepSink(a: a, recs: List[List[u8]].New(a))
    mcm := GenerateModule(a, &um, mut msink).Must()
    Assert(mcm.module_var_count == 5)
    Assert(mcm.local_exports.Len() == 5)

    // Body 1 is `add(a, b) { return a + b; }`: zero LdModuleVar/StModuleVar, Add reads param regs 1 and 2.
    add_rec := try RecordOf(a, &msink, 1)
    Assert(add_rec.param_count == 2)
    Assert(!(try HasOp(&add_rec, ops.Op.LdModuleVar)))
    Assert(!(try HasOp(&add_rec, ops.Op.StModuleVar)))
    var saw_param_add := false
    var pc: u32 = 0
    for pc < Trunc[u32](add_rec.code.Len()) {
        ins := DecodeInstruction(add_rec.code.Items(), pc).Must()
        if ins.op == ops.Op.Add && ins.operands[1].val == 1 && ins.operands[2].val == 2 {
            saw_param_add = true
        }
        pc += u32(ins.len)
    }
    Assert(saw_param_add)

    // Resolve the actual dense slots assigned to `m0` and `m1` (hoisted functions precede lexical decls).
    m0_atom := um.atoms.Lookup("m0")
    m1_atom := um.atoms.Lookup("m1")
    var m0_slot: u32 = 999
    var m1_slot: u32 = 999
    for mv in mcm.module_vars {
        if mv.name_atom == m0_atom {
            m0_slot = mv.slot
        } else if mv.name_atom == m1_atom {
            m1_slot = mv.slot
        }
    }
    Assert(m0_slot != 999 && m1_slot != 999)

    // Body 2 is `arr = (x, y) => x * y + m0`: Mul reads param regs 1 & 2, and exactly ONE LdModuleVar for m0.
    arr_rec := try RecordOf(a, &msink, 2)
    Assert(arr_rec.param_count == 2)
    var arr_ld_mod := 0
    var arr_param_mul := false
    pc = 0
    for pc < Trunc[u32](arr_rec.code.Len()) {
        ins := DecodeInstruction(arr_rec.code.Items(), pc).Must()
        if ins.op == ops.Op.LdModuleVar {
            Assert(ins.operands[1].val == i64(m0_slot))
            arr_ld_mod += 1
        }
        if ins.op == ops.Op.Mul && ins.operands[1].val == 1 && ins.operands[2].val == 2 {
            arr_param_mul = true
        }
        pc += u32(ins.len)
    }
    Assert(arr_ld_mod == 1 && arr_param_mul)

    // Nested arrow `(b) => a + b + m1` inside `mk(a)`: captures `a` via LdCapture, reads `b` from param reg 1, reads `m1` via LdModuleVar.
    var saw_nested := false
    for fi in 1..msink.recs.Len() {
        r := try RecordOf(a, &msink, Trunc[u32](fi))
        if r.kind == FunctionKind.Arrow && r.param_count == 1 && (try HasOp(&r, ops.Op.LdCapture)) && (try HasOp(&r, ops.Op.LdModuleVar)) {
            saw_nested = true
            var ld_m := 0
            pc = 0
            for pc < Trunc[u32](r.code.Len()) {
                ins := DecodeInstruction(r.code.Items(), pc).Must()
                if ins.op == ops.Op.LdModuleVar {
                    Assert(ins.operands[1].val == i64(m1_slot))
                    ld_m += 1
                }
                pc += u32(ins.len)
            }
            Assert(ld_m == 1)
        }
    }
    Assert(saw_nested)
}
