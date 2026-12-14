// regression: one type summary index serves every compile of a project, on any thread. `TypeSummaryIndex` holds an
// arena and a growable list, so it is not `Share`, and an embedder rebuilt it for each module it compiled. A frozen
// index is built once and is `Share`: compiles against it give the same LUMA bytes as compiles against an index built
// for each of them, whether they run one after another or in concurrent tasks on the scheduler's threads, and a
// builder layered over it (`Over`) sees its own registrations ahead of the frozen ones.

import oct_exec.agents
import std.atomic
import std.simd

const Vx39Tasks: int = 4
const Vx39Routes: int = 3
const Vx39Modules: int = 4

const Vx39MoneySrc: str = "export interface Money { cents: IntRange<1, 1000000>; currency: string }\n"
const Vx39MoneyV2Src: str = "export interface Money { cents: IntRange<1, 1000000>; currency: string; note?: string }\n"
const Vx39OrderSrc: str = """
import type { Money } from "./money.ts";
export interface Order { id: Uuid; total: Money }
export interface Receipt { orderId: Uuid; status: "accepted" | "queued" }
"""
const Vx39BarrelSrc: str = """
export type * from "./order.ts";
export type { Money } from "./money.ts";
"""
const Vx39OtherSrc: str = "export interface Unrelated { flag: boolean }\n"

const Vx39OrderRoute: str = """
import type { Order } from "../dto/index.ts";
function schema(d) { return d; }
export const s = schema<Order>();
"""
const Vx39ReceiptRoute: str = """
import type { Receipt } from "../dto/order.ts";
function schema(d) { return d; }
export const s = schema<Receipt>();
"""
const Vx39MoneyRoute: str = """
import type { Money } from "../dto/money.ts";
function schema(d) { return d; }
export const s = schema<Money>();
"""

// The project's summaries, registered in a new builder on `a`.
Vx39Index(a: &Arena, ids: []str, srcs: []str): VxspError!TypeSummaryIndex from a {
    var idx := TypeSummaryIndex.New(a)
    for i in 0..ids.Len() {
        try idx.AddSource(ids[i], srcs[i], false)
    }
    return idx
}

// What `Vx39Task`s read: the frozen index, each route's id and source, and the bytes each must compile to.
view struct Vx39Shared {
    index: &FrozenTypeSummaryIndex
    ids: []str
    srcs: []str
    want: [][]u8
    matched: atomic.Atomic[u32]
}

// Compiles every route against the shared frozen index in an arena of its own, counting results equal to `want`.
Vx39Task(heap: &agents.ProcessHeap, sh: &Vx39Shared) {
    var a := Arena.New(heap) else {
        return
    }
    defer a.Free()
    for r in 0..sh.ids.Len() {
        got := CompileToLumaWithFrozenIndex(&a, sh.ids[r], sh.srcs[r], true, JsxOptions.Default(), sh.index) else {
            continue
        }
        if simd.Equal(got, sh.want[r]) {
            // relaxed; read after the scope joins every task
            _ = sh.matched.FetchAdd(1, atomic.Relaxed)
        }
    }
}

test "a frozen type summary index compiles like a per-compile index, also from concurrent tasks" (sys: &System) {
    a := sys.arena
    ids: [Vx39Modules]str = ["/dto/money.ts", "/dto/order.ts", "/dto/index.ts", "/lib/other.ts"]
    srcs: [Vx39Modules]str = [Vx39MoneySrc, Vx39OrderSrc, Vx39BarrelSrc, Vx39OtherSrc]
    route_ids: [Vx39Routes]str = ["/routes/order.ts", "/routes/receipt.ts", "/routes/money.ts"]
    route_srcs: [Vx39Routes]str = [Vx39OrderRoute, Vx39ReceiptRoute, Vx39MoneyRoute]

    builder := Vx39Index(a, &ids, &srcs).Must()
    frozen := builder.Freeze(a).Must()
    Assert(frozen.Len() == Vx39Modules)
    Assert(simd.Equal(frozen.GetVxts("/dto/order.ts").Must(), builder.GetVxts("/dto/order.ts").Must()))
    Assert(frozen.GetVxts("/dto/missing.ts").IsNone())

    var want := List[[]u8].New(a)
    for r in 0..Vx39Routes {
        // A new builder per compile, as before the frozen index.
        per := Vx39Index(a, &ids, &srcs).Must()
        bytes := CompileToLumaWithTypeIndex(a, route_ids[r], route_srcs[r], true, JsxOptions.Default(), &per).Must()
        got := CompileToLumaWithFrozenIndex(a, route_ids[r], route_srcs[r], true, JsxOptions.Default(), &frozen).Must()
        Assert(simd.Equal(got, bytes))
        want.Push(bytes).Must()
    }

    sh := Vx39Shared(index: &frozen, ids: &route_ids, srcs: &route_srcs, want: want.Items(), matched: atomic.Atomic[u32].New(0))
    scope s := sys.io.Scope() {
        for _ in 0..Vx39Tasks {
            s.go Vx39Task(sys.heap, &sh)
        }
    }
    // relaxed; the scope joined every task
    Assert(sh.matched.Load(atomic.Relaxed) == Trunc[u32](Vx39Tasks * Vx39Routes))
}

test "a builder over a frozen index reads its own registrations first" (sys: &System) {
    a := sys.arena
    ids: [Vx39Modules]str = ["/dto/money.ts", "/dto/order.ts", "/dto/index.ts", "/lib/other.ts"]
    srcs: [Vx39Modules]str = [Vx39MoneySrc, Vx39OrderSrc, Vx39BarrelSrc, Vx39OtherSrc]
    base := Vx39Index(a, &ids, &srcs).Must()
    frozen := base.Freeze(a).Must()

    // The same summaries with `money.ts` registered again, latest wins: flat, and layered over the frozen ones.
    var flat := Vx39Index(a, &ids, &srcs).Must()
    flat.AddSource("/dto/money.ts", Vx39MoneyV2Src, false).Must()
    var over := TypeSummaryIndex.Over(a, &frozen)
    over.AddSource("/dto/money.ts", Vx39MoneyV2Src, false).Must()
    Assert(over.Len() == Vx39Modules + 1)
    over_fp := over.Fingerprint()
    flat_fp := flat.Fingerprint()
    Assert(simd.Equal(&over_fp, &flat_fp))
    flat_bytes := CompileToLumaWithTypeIndex(a, "/routes/order.ts", Vx39OrderRoute, true, JsxOptions.Default(), &flat).Must()
    over_bytes := CompileToLumaWithTypeIndex(a, "/routes/order.ts", Vx39OrderRoute, true, JsxOptions.Default(), &over).Must()
    Assert(simd.Equal(flat_bytes, over_bytes))

    // Freezing a layered builder keeps the winner of each id, so a second freeze compiles the same.
    refrozen := over.Freeze(a).Must()
    Assert(refrozen.Len() == Vx39Modules)
    re_bytes := CompileToLumaWithFrozenIndex(a, "/routes/order.ts", Vx39OrderRoute, true, JsxOptions.Default(), &refrozen).Must()
    Assert(simd.Equal(flat_bytes, re_bytes))
    old_bytes := CompileToLumaWithFrozenIndex(a, "/routes/order.ts", Vx39OrderRoute, true, JsxOptions.Default(), &frozen).Must()
    Assert(!simd.Equal(flat_bytes, old_bytes))
}
