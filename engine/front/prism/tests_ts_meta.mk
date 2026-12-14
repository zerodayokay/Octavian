// Why: Regression tests for opt-in TypeScript side-table metadata collection.
// What: Verifies `ParseOptions.collect_ts_meta` records annotations, type declarations, type-only imports, arrow adoption, rewind cleanliness, and dropped overload cleanup while staying empty by default.
// How: Parses representative `.ts` / `.tsx` modules with `collect_ts_meta: false` and `true` and asserts exact byte slices and counts on `ParseUnit.ts_meta`.

TsMetaSlice(u: &ParseUnit, s: u32, e: u32): str {
    if e <= s || int(e) > u.source_bytes.Len() {
        return ""
    }
    return str.From(u.source_bytes[int(s)..int(e)]) else { "" }
}

ParseTsMetaMod(a: &Arena, text: str, collect: bool): ?ParseUnit from a {
    src := Source.FromStr(a, "m.ts", text, SourceKind.TypeScriptModule, ParseGoal.ModuleGoal) else { return none }
    var opts := ParseOptions.Default()
    opts.collect_ts_meta = collect
    unit := ParseSource(a, src, opts) else { return none }
    if unit.canonical_error.IsSome() || unit.diagnostics.Len() != 0 {
        return none
    }
    return some(unit)
}

test "default collect_ts_meta false leaves ts_meta empty" (sys: &System) {
    a := sys.arena
    src := """
import type { Foo } from "./foo.ts";
export interface Money { cents: number; }
const x: number = 3;
function id<T>(v: T): T { return v; }
"""
    u := ParseTsMetaMod(a, src, false).Must()
    Assert(u.ts_meta.annots.Len() == 0)
    Assert(u.ts_meta.decls.Len() == 0)
    Assert(u.ts_meta.imports.Len() == 0)
}

test "collect_ts_meta collects bindings, params, returns, type params, calls, as/satisfies, decls & type imports" (sys: &System) {
    a := sys.arena
    src := """
import type { Foo, Bar } from "./types.ts";
export interface Money { cents: number; }
export type Pair<A, B> = { first: A; second: B };
declare module "velox:auth" { export function check(): boolean; }
function id<T>(value: T, opt?: string, ...rest: number[]): T {
    const x: number = value as unknown as number;
    const y = ({ cents: 1 } satisfies Money)!;
    return value;
}
const r: string = id<string>("ok");
const fn1 = <U>(u: U): U => u;
const fn2 = async (a?: number): Promise<string> => String(a);
try {} catch (e: unknown) {}
class Box<T> {
    val?: T;
}
"""
    u := ParseTsMetaMod(a, src, true).Must()
    // Type-only import recorded with exact specifier and clause.
    Assert(u.ts_meta.imports.Len() == 1)
    imp := u.ts_meta.imports[0]
    Assert(imp.is_type_only && !imp.is_export)
    Assert(TsMetaSlice(&u, imp.spec_start, imp.spec_end) == "\"./types.ts\"")
    Assert(TsMetaSlice(&u, imp.clause_start, imp.clause_end) == "{ Foo, Bar }")

    // Declarations: interface Money (exported), type Pair (exported), declare module "velox:auth".
    Assert(u.ts_meta.decls.Len() == 3)
    Assert(u.ts_meta.decls[0].kind == TsDeclKind.Interface && u.ts_meta.decls[0].exported)
    Assert(TsMetaSlice(&u, u.ts_meta.decls[0].name_start, u.ts_meta.decls[0].name_start + u.ts_meta.decls[0].name_len) == "Money")
    Assert(u.ts_meta.decls[1].kind == TsDeclKind.TypeAlias && u.ts_meta.decls[1].exported)
    Assert(u.ts_meta.decls[2].kind == TsDeclKind.AmbientModule && !u.ts_meta.decls[2].exported)

    // Verify presence of every annotation kind and exact type slices.
    var saw_var_num := false
    var saw_var_str := false
    var saw_call_str := false
    var saw_as_unknown := false
    var saw_satisfies := false
    var saw_non_null := false
    var saw_catch := false
    var saw_class_field := false
    var saw_generic_arrow_tp := false
    var saw_async_arrow_ret := false
    var saw_opt_param := false
    var saw_rest_param := false

    for an in u.ts_meta.annots {
        t := TsMetaSlice(&u, an.type_start, an.type_end)
        match an.kind {
            .VarBinding {
                if t == "number" { saw_var_num = true }
                if t == "string" { saw_var_str = true }
            }
            .CallTypeArgs {
                if t == "<string>" { saw_call_str = true }
            }
            .AsExpr {
                if t == "unknown" { saw_as_unknown = true }
            }
            .SatisfiesExpr {
                if t == "Money" { saw_satisfies = true }
            }
            .NonNullExpr { saw_non_null = true }
            .CatchParam {
                if t == "unknown" { saw_catch = true }
            }
            .ClassField {
                if t == "T" && (an.flags & TsAnnotFlagOptional) != 0 { saw_class_field = true }
            }
            .TypeParams {
                if t == "<U>" && an.body_id != 0 { saw_generic_arrow_tp = true }
            }
            .ReturnType {
                if t == "Promise<string>" && an.body_id != 0 { saw_async_arrow_ret = true }
            }
            .Param {
                if t == "string" && (an.flags & TsAnnotFlagOptional) != 0 { saw_opt_param = true }
                if t == "number[]" && (an.flags & TsAnnotFlagRest) != 0 { saw_rest_param = true }
            }
            _ {}
        }
    }
    Assert(saw_var_num)
    Assert(saw_var_str)
    Assert(saw_call_str)
    Assert(saw_as_unknown)
    Assert(saw_satisfies)
    Assert(saw_non_null)
    Assert(saw_catch)
    Assert(saw_class_field)
    Assert(saw_generic_arrow_tp)
    Assert(saw_async_arrow_ret)
    Assert(saw_opt_param)
    Assert(saw_rest_param)
}

test "collect_ts_meta rewind on comparison and dropped overload leave zero stale spans" (sys: &System) {
    a := sys.arena
    src := """
function f(x: string): string;
function f(x: number): number;
function f(x: string | number): string | number {
    const cmp = a < b && c > d;
    const cond = ok ? (x) : y;
    return x;
}
"""
    u := ParseTsMetaMod(a, src, true).Must()
    // Only the concrete implementation body (body_id == 1) survives; no stale overload params/returns and no CallTypeArgs!
    var param_cnt := 0
    var ret_cnt := 0
    var call_tp_cnt := 0
    for an in u.ts_meta.annots {
        match an.kind {
            .Param {
                param_cnt += 1
                Assert(an.body_id == 1)
                Assert(TsMetaSlice(&u, an.type_start, an.type_end) == "string | number")
            }
            .ReturnType {
                ret_cnt += 1
                Assert(an.body_id == 1)
                Assert(TsMetaSlice(&u, an.type_start, an.type_end) == "string | number")
            }
            .CallTypeArgs { call_tp_cnt += 1 }
            _ {}
        }
    }
    Assert(param_cnt == 1)
    Assert(ret_cnt == 1)
    Assert(call_tp_cnt == 0)
}
