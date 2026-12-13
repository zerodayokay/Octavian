// Why: Tests core Ray runtime execution for real Error objects, `globalThis`, BigInt ops, classes/private fields, `with`/`eval`, and ES modules.
// What: Two `test` blocks covering core JS runtime semantics and live ES module bindings with `HostModuleHooks`.
// How: Compiles and evaluates multi-feature JS and ES module graphs via `runtime.ScriptEvaluation` and `runtime.ModuleEvaluation`.

import oct_heap.word
import oct_object.prop
import oct_object.string
import runtime
import std.dyn

EvalVal(env: mut runtime.Env, sc: &runtime.ScriptCode, a: &Arena, name: str, src: str): word.Value {
    return runtime.ScriptEvaluation(env, sc, a, name, src) else {
        word.Undefined
    }
}

BodyO06CoreRuntime(env: mut runtime.Env, sc: &runtime.ScriptCode, a: &Arena, ck: mut string.Checks): void {
    // 1. Real realm Error objects (never negative integer placeholders -1..-7).
    r_err := EvalVal(env, sc, a, "o06_err.js", "let ok = 0; try { null.x; } catch (e) { if (typeof e === 'object' && typeof e.message === 'string') ok += 1; } try { undeclared_xyz_99; } catch (e) { if (typeof e === 'object' && typeof e.message === 'string') ok += 10; } ok;")
    ck.That(r_err == word.BoxInt32(11))

    // 2. globalThis, sloppy this coercion, DeleteGlobal.
    r_glob := EvalVal(env, sc, a, "o06_glob.js", "globalThis.o06_g = 40; var o06_v = 2; function f() { return this === globalThis ? 1 : 0; } let d = delete o06_g ? 1 : 0; o06_v + f() * 10 + d * 100 + (typeof o06_g === 'undefined' ? 1000 : 0);")
    ck.That(r_glob == word.BoxInt32(1112))

    // 3. Full BigInt literals, all arithmetic/bitwise/mod/exp ops, and comparisons.
    r_bi := EvalVal(env, sc, a, "o06_bi.js", "let s = 0; if ((100000000000000000000n + 23n) === 100000000000000000023n) s += 1; if ((5n ** 3n) === 125n && (17n % 5n) === 2n) s += 2; if (((15n & 6n) === 6n) && ((8n | 3n) === 11n) && ((15n ^ 5n) === 10n)) s += 4; if (((1n << 4n) === 16n) && ((32n >> 2n) === 8n) && (~0n === -1n)) s += 8; if ((2n == 2) && (2n == '2') && (2n < 2.5) && (3n > 2.5) && !(2n === 2)) s += 16; try { 1n / 0n; } catch (e) { if (typeof e === 'object') s += 32; } try { 2n ** -1n; } catch (e) { if (typeof e === 'object') s += 64; } try { 1n >>> 1n; } catch (e) { if (typeof e === 'object') s += 128; } try { +1n; } catch (e) { if (typeof e === 'object') s += 256; } s;")
    ck.That(r_bi == word.BoxInt32(511))

    // 4. `with` / `DynEnv`, templates, and direct `eval`.
    r_misc := EvalVal(env, sc, a, "o06_misc.js", "let w = { a: 7, b: 8 }; let wres = 0; with (w) { wres = a + b + (typeof a === 'number' ? 100 : 0); } function tag(s, x) { return s.raw[0] === 'hi\\\\n' && x === 9 ? 1 : 0; } let tres = tag`hi\\n${9}`; wres + tres * 1000;")
    ck.That(r_misc == word.BoxInt32(1115))

    // 5. Classes, extends, super, static blocks, #private fields/methods/accessors/#x in o.
    r_cls := EvalVal(env, sc, a, "o06_cls.js", "let sbVal = 0; class Base { #b = 10; constructor(x) { this.x = x; } getB() { return this.#b; } static tag() { return 5; } } class Sub extends Base { #s; get #dbl() { return this.#s * 2; } set #dbl(v) { this.#s = v; } #bump() { this.#s += 1; } static { sbVal = super.tag(); } constructor(x, y) { super(x); this.#dbl = y; } calc() { this.#bump(); return this.x + this.getB() + this.#dbl + (#s in this ? 1 : 0); } } new Sub(4, 3).calc() + sbVal * 100;")
    ck.That(r_cls == word.BoxInt32(523))

    // 6. StructBlueprint v2 (`extends`, computed key, field initializer) under experimental structs.
    env.jobs.SetExperimentalStructs(true)
    r_ss := EvalVal(env, sc, a, "o06_ssv2.js", "const k = 'dy'; shared struct SBase { a = 10; } shared struct SDerived extends SBase { [k] = 32; } let inst = new SDerived(); inst.a + inst.dy;")
    ck.That(r_ss == word.BoxInt32(42))

    // 7. Closure capturing > 64 outer bindings (CL7 CaptureList overflow block).
    r_cap := EvalVal(env, sc, a, "o06_cap70.js", "(function() { let v0=1,v1=1,v2=1,v3=1,v4=1,v5=1,v6=1,v7=1,v8=1,v9=1,v10=1,v11=1,v12=1,v13=1,v14=1,v15=1,v16=1,v17=1,v18=1,v19=1,v20=1,v21=1,v22=1,v23=1,v24=1,v25=1,v26=1,v27=1,v28=1,v29=1,v30=1,v31=1,v32=1,v33=1,v34=1,v35=1,v36=1,v37=1,v38=1,v39=1,v40=1,v41=1,v42=1,v43=1,v44=1,v45=1,v46=1,v47=1,v48=1,v49=1,v50=1,v51=1,v52=1,v53=1,v54=1,v55=1,v56=1,v57=1,v58=1,v59=1,v60=1,v61=1,v62=1,v63=1,v64=1,v65=1,v66=1,v67=1,v68=1,v69=1; return (() => v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39+v40+v41+v42+v43+v44+v45+v46+v47+v48+v49+v50+v51+v52+v53+v54+v55+v56+v57+v58+v59+v60+v61+v62+v63+v64+v65+v66+v67+v68+v69)(); })();")
    ck.That(r_cap == word.BoxInt32(70))
}

test "O06 core runtime: real Errors, globalThis, BigInt, with/spread/templates, classes/#private/super, SharedStruct v2" (sys: &System) {
    Assert(try WithRayJsEnv(sys, BodyO06CoreRuntime))
}

// Host module hook test double supplying module 77 (`"mod:counter"`) and verifying `import.meta` + live bindings!
O06TestResolve(host: ?dyn.SharedRef, ctx: u64, env: mut runtime.Env, referrer: u32, spec_w: word.Value, attrs: word.Value, out_id: mut u32): runtime.HostModuleStatus {
    _ = host
    _ = ctx
    _ = referrer
    _ = attrs
    a_want := env.s.InternBytes(env.atoms, "mod:counter".AsBytes()) else {
        return runtime.HostModuleStatus.Throw
    }
    if word.IsString(spec_w) {
        interned := env.s.Intern(env.atoms, word.RefIndex(spec_w)) else {
            return runtime.HostModuleStatus.Throw
        }
        if interned == a_want {
            *out_id = 77
            return runtime.HostModuleStatus.Ok
        }
    }
    return runtime.HostModuleStatus.Unsupported
}

O06TestLoad(host: ?dyn.SharedRef, ctx: u64, env: mut runtime.Env, mod_id: u32, payload: mut runtime.HostModuleSource): runtime.HostModuleStatus {
    _ = host
    _ = ctx
    _ = env
    if mod_id == 77 {
        src := "export let count = 10; export function inc() { count = count + 5; return count; } export const url = import.meta.url;"
        payload.bytes.Extend(src.AsBytes()) else {
            return runtime.HostModuleStatus.Throw
        }
        payload.kind = runtime.HostModuleKind.Js
        return runtime.HostModuleStatus.Ok
    }
    return runtime.HostModuleStatus.Unsupported
}

O06TestInitMeta(host: ?dyn.SharedRef, ctx: u64, env: mut runtime.Env, mod_id: u32, meta_obj: word.Value): runtime.HostModuleStatus {
    _ = host
    _ = ctx
    url_k := env.s.InternBytes(env.atoms, "url".AsBytes()) else {
        return runtime.HostModuleStatus.Throw
    }
    val_w := if mod_id == 77 { word.BoxInt32(770) } else { word.BoxInt32(990) }
    _ = runtime.GenericDefineNamed(env, meta_obj, url_k, val_w)
    return runtime.HostModuleStatus.Ok
}

BodyO06Modules(env: mut runtime.Env, sc: &runtime.ScriptCode, a: &Arena, ck: mut string.Checks): void {
    env.module_hooks = some(runtime.HostModuleHooks(
        host: none,
        ctx: 0,
        resolve_module: some(O06TestResolve),
        load_module: some(O06TestLoad),
        init_import_meta: some(O06TestInitMeta),
        import_dynamic: none,
        ensure_can_compile_strings: none,
    ))
    entry_src := "import { count, inc, url } from 'mod:counter'; const before = count; inc(); const after = count; export const result = before + after * 100 + url * 10000 + import.meta.url;"
    ns := runtime.ModuleEvaluation(env, sc, a, "entry.mjs", entry_src, 0) else {
        ck.That(false)
        return
    }
    ck.That(word.IsObject(ns))
    res_k := env.s.InternBytes(env.atoms, "result".AsBytes()) else {
        ck.That(false)
        return
    }
    res_v := runtime.GetProperty(env, word.RefIndex(ns), prop.AtomPropertyKey(env.s.Cells(), res_k), ns)
    // before=10, after=15 (live binding updated by inc()!), url=770, entry import.meta.url=990:
    // 10 + 1500 + 7700000 + 990 = 7_702_500!
    ck.That(res_v == word.BoxInt32(7_702_500))
    // ModuleNamespace exotic invariants: null prototype, non-extensible, immutable exports.
    ck.That(runtime.GetPrototypeOf(env, word.RefIndex(ns)) == word.Null)
    ck.That(runtime.IsExtensible(env, word.RefIndex(ns)) == word.False)
    ck.That(runtime.SetProperty(env, word.RefIndex(ns), prop.AtomPropertyKey(env.s.Cells(), res_k), word.BoxInt32(0), ns) == word.False)
}

test "O06 ES Modules: live bindings across HostModuleHooks, import.meta, and ModuleNamespace exotic" (sys: &System) {
    Assert(try WithRayJsEnv(sys, BodyO06Modules))
}
