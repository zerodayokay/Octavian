import std.simd

// Comprehensive unit tests for
// Cross-file `"VXTS"` v1 TypeSummary binary codec, `VxTypeSummaryIndex`, barrel re-exports,
// cross-file generics, qualified namespace access, inline `import { type ... }`, and adversarial G1 tests.

TestBuildSampleIndex(a: &Arena): VxspError!VxTypeSummaryIndex from a {
    var idx := VxTypeSummaryIndex.New(a)
    money_src := """
        export interface Money {
            cents: IntRange<1, 1000000>;
            label?: MinLen<1> & MaxLen<16>;
        }
        export function formatCents(n: number): string { return String(n); }
    """
    order_src := """
        import type { Money } from "./money.ts";
        type Currency = "USD" | "EUR" | "GBP";
        type UnusedPrivateSecret = { ssn: string };

        export interface OrderItem {
            sku: MinLen<2> & MaxLen<32>;
            qty: IntRange<1, 500>;
        }
        export interface CreateOrder {
            customerId: Uuid;
            currency: Currency;
            total: Money;
            couponCode?: MinLen<3> & MaxLen<12>;
            items: OrderItem[] & MinLen<1> & MaxLen<100>;
        }
        export interface OrderReceipt {
            orderId: Uuid;
            status: "accepted" | "queued";
            createdAt: IsoDate;
        }
    """
    barrel_src := """
        export type * from "./money.ts";
        export type { CreateOrder } from "./order.ts";
        export type * from "./order.ts";
    """
    page_src := """
        export type Page<T> = {
            items: T[];
            total: Int;
        };
    """
    try idx.AddSource("src/dto/money.ts", money_src, false)
    try idx.AddSource("src/dto/order.ts", order_src, false)
    try idx.AddSource("src/dto/index.ts", barrel_src, false)
    try idx.AddSource("src/dto/page.ts", page_src, false)
    return idx
}

const TestInlineCreateOrderSrc: str = """
    interface Money {
        cents: IntRange<1, 1000000>;
        label?: MinLen<1> & MaxLen<16>;
    }
    type Currency = "USD" | "EUR" | "GBP";
    interface OrderItem {
        sku: MinLen<2> & MaxLen<32>;
        qty: IntRange<1, 500>;
    }
    interface CreateOrder {
        customerId: Uuid;
        currency: Currency;
        total: Money;
        couponCode?: MinLen<3> & MaxLen<12>;
        items: OrderItem[] & MinLen<1> & MaxLen<100>;
    }
    interface OrderReceipt {
        orderId: Uuid;
        status: "accepted" | "queued";
        createdAt: IsoDate;
    }
    type Page<T> = {
        items: T[];
        total: Int;
    };
"""

test "direct cross-file import type in schema<T>() and route.*<Req, Res> has exact byte-for-byte VXSP parity" (sys: &System) {
    a := sys.arena
    var idx := TestBuildSampleIndex(a).Must()

    route_src := """
        import type { CreateOrder, OrderReceipt } from "../dto/order.ts";
        const s = schema<CreateOrder>();
        const r = route.post<CreateOrder, OrderReceipt>("/orders", { status: 201 }, (req) => req);
    """

    inline_req := LowerTsSchemaToVxsp(a, TestInlineCreateOrderSrc, "CreateOrder").Must()
    inline_res := LowerTsSchemaToVxsp(a, TestInlineCreateOrderSrc, "OrderReceipt").Must()
    cross_req := LowerTsSchemaToVxspWithIndex(a, "src/routes/orders.ts", route_src, "CreateOrder", &idx).Must()
    cross_res := LowerTsSchemaToVxspWithIndex(a, "src/routes/orders.ts", route_src, "OrderReceipt", &idx).Must()
    Assert(simd.Equal(inline_req, cross_req))
    Assert(simd.Equal(inline_res, cross_res))

    // Full `ParseSource` lowering via `ParseOptions.vx_type_index` + `vx_module_id`.
    psrc := Source.FromStr(a, "src/routes/orders.ts", route_src, SourceKind.TypeScriptModule, ParseGoal.ModuleGoal).Must()
    var opts := ParseOptions.Default()
    opts.velox_schema_lowering = true
    opts.vx_type_index = some(&idx)
    opts.vx_module_id = "src/routes/orders.ts"
    unit := ParseSource(a, psrc, opts).Must()
    Assert(unit.canonical_error.IsNone())

    exp_req_b64 := VxEncodeBase64(a, inline_req).Must()
    exp_res_b64 := VxEncodeBase64(a, inline_res).Must()
    var req_hits := 0
    var res_hits := 0
    for sl in unit.lits.strings {
        sv := str.From(sl.cooked) else { "" }
        if sv == exp_req_b64 { req_hits += 1 }
        if sv == exp_res_b64 { res_hits += 1 }
    }
    Assert(req_hits == 2)
    Assert(res_hits == 1)
}

test "transitive 3-file barrel chain, unexported helper isolation, .js->.ts, and default/local re-exports" (sys: &System) {
    a := sys.arena
    var idx := TestBuildSampleIndex(a).Must()

    // Add default interface export, local alias re-export, and re-exported import.
    extra_src := """
        import type { Money } from "./money.ts";
        interface LocalSecret {
            tag: Pattern<"^[a-z]+$">;
        }
        export type { LocalSecret as PublicTag };
        export type { Money as Amount };
        export default interface DefaultOrder {
            amount: Money;
            tag: LocalSecret;
        }
    """
    idx.AddSource("src/dto/extra.ts", extra_src, false).Must()

    // 1. 3-file barrel chain (`route.ts` -> `dto/index.ts` -> `dto/order.ts` -> `dto/money.ts`)
    //    with a conflicting local `type Currency = number` in `route.ts` that MUST NOT shadow `order.ts`'s private `Currency`!
    barrel_route := """
        import type { CreateOrder, OrderReceipt } from "../dto";
        type Currency = number;
        const s = schema<CreateOrder>();
    """
    inline_req := LowerTsSchemaToVxsp(a, TestInlineCreateOrderSrc, "CreateOrder").Must()
    inline_res := LowerTsSchemaToVxsp(a, TestInlineCreateOrderSrc, "OrderReceipt").Must()
    got_req := LowerTsSchemaToVxspWithIndex(a, "src/routes/orders.ts", barrel_route, "CreateOrder", &idx).Must()
    got_res := LowerTsSchemaToVxspWithIndex(a, "src/routes/orders.ts", barrel_route, "OrderReceipt", &idx).Must()
    Assert(simd.Equal(inline_req, got_req))
    Assert(simd.Equal(inline_res, got_res))

    // 2. TypeScript ESM `.js` specifier mapping (`../dto/order.js` -> `src/dto/order.ts`).
    js_ext_route := "import type { CreateOrder } from \"../dto/order.js\";"
    got_js_ext := LowerTsSchemaToVxspWithIndex(a, "src/routes/orders.ts", js_ext_route, "CreateOrder", &idx).Must()
    Assert(simd.Equal(inline_req, got_js_ext))

    // 3. Default type import, local `export type { LocalSecret as PublicTag }`, and re-exported import `Amount`.
    extra_route := """
        import type DefaultOrder from "../dto/extra.ts";
        import type { PublicTag, Amount } from "../dto/extra.ts";
    """
    def_bytes := LowerTsSchemaToVxspWithIndex(a, "src/routes/x.ts", extra_route, "DefaultOrder", &idx).Must()
    def_plan := TestDecodeVxsp(a, def_bytes).Must()
    Assert(def_plan.name == "DefaultOrder")
    dm := def_plan.objects.Items()[Cast[int](def_plan.nodes.Items()[Cast[int](def_plan.root_idx)].meta_idx)]
    Assert(int(dm.fields_len) == 2)
    Assert(TestFindField(&def_plan, dm, "amount").IsSome())
    Assert(TestFindField(&def_plan, dm, "tag").IsSome())

    tag_bytes := LowerTsSchemaToVxspWithIndex(a, "src/routes/x.ts", extra_route, "PublicTag", &idx).Must()
    tag_plan := TestDecodeVxsp(a, tag_bytes).Must()
    tm := tag_plan.objects.Items()[Cast[int](tag_plan.nodes.Items()[Cast[int](tag_plan.root_idx)].meta_idx)]
    f_tag := TestFindField(&tag_plan, tm, "tag").Must()
    Assert(tag_plan.nodes.Items()[Cast[int](f_tag.plan_idx)].tag == VxPlanTag.RegexStr)
    Assert(tag_plan.nodes.Items()[Cast[int](f_tag.plan_idx)].pattern == "^[a-z]+$")

    amt_bytes := LowerTsSchemaToVxspWithIndex(a, "src/routes/x.ts", extra_route, "Amount", &idx).Must()
    inline_money := LowerTsSchemaToVxsp(a, TestInlineCreateOrderSrc, "Money").Must()
    amt_plan := TestDecodeVxsp(a, amt_bytes).Must()
    im_plan := TestDecodeVxsp(a, inline_money).Must()
    Assert(amt_plan.nodes.Len() == im_plan.nodes.Len())

    // 4. Unexported local helper `Currency` MUST NOT leak as an external export from `dto/order.ts`!
    leak_src := "import type { Currency } from \"../dto/order.ts\";"
    var leak_failed := false
    _ = LowerTsSchemaToVxspWithIndex(a, "src/routes/leak.ts", leak_src, "Currency", &idx) else {
        leak_failed = true
        inline_req
    }
    Assert(leak_failed)
}

test "cross-file generics, Pick/Omit/Partial/Required, refinements, inline type specifiers, and namespace Dto.T" (sys: &System) {
    a := sys.arena
    var idx := TestBuildSampleIndex(a).Must()

    // Add a nested namespace barrel `export type * as Orders from "./order.ts"`.
    idx.AddSource("src/dto/ns_barrel.ts", "export type * as Orders from \"./order.ts\";", false).Must()

    // 1. Cross-file generic `Page<CreateOrder>` + hygiene against caller's `type Wrap<T>`.
    gen_route := """
        import type { Page } from "../dto/page.ts";
        import type { CreateOrder } from "../dto/index.ts";
        type Wrap<T> = Page<T>;
    """
    inline_page := LowerTsSchemaToVxsp(a, TestInlineCreateOrderSrc, "Page<CreateOrder>").Must()
    cross_page := LowerTsSchemaToVxspWithIndex(a, "src/routes/p.ts", gen_route, "Page<CreateOrder>", &idx).Must()
    Assert(simd.Equal(inline_page, cross_page))
    wrap_page := LowerTsSchemaToVxspWithIndex(a, "src/routes/p.ts", gen_route, "Wrap<CreateOrder>", &idx).Must()
    wp := TestDecodeVxsp(a, wrap_page).Must()
    ip := TestDecodeVxsp(a, inline_page).Must()
    Assert(wp.nodes.Len() == ip.nodes.Len())

    // 2. Pick / Omit / Partial / Required / Strict over imported `CreateOrder`.
    util_route := """
        import type { CreateOrder } from "../dto/order.ts";
        type Picked = Pick<CreateOrder, "customerId" | "currency">;
        type Omitted = Omit<CreateOrder, "couponCode">;
        type Patched = Partial<CreateOrder>;
        type AllReq = Required<CreateOrder>;
        type StrictOrder = Strict<CreateOrder>;
    """
    pk_b := LowerTsSchemaToVxspWithIndex(a, "src/routes/u.ts", util_route, "Picked", &idx).Must()
    pk_p := TestDecodeVxsp(a, pk_b).Must()
    pk_m := pk_p.objects.Items()[Cast[int](pk_p.nodes.Items()[Cast[int](pk_p.root_idx)].meta_idx)]
    Assert(int(pk_m.fields_len) == 2 && pk_m.required_mask == 0b11)

    om_b := LowerTsSchemaToVxspWithIndex(a, "src/routes/u.ts", util_route, "Omitted", &idx).Must()
    om_p := TestDecodeVxsp(a, om_b).Must()
    om_m := om_p.objects.Items()[Cast[int](om_p.nodes.Items()[Cast[int](om_p.root_idx)].meta_idx)]
    Assert(int(om_m.fields_len) == 4 && TestFindField(&om_p, om_m, "couponCode").IsNone())

    pt_b := LowerTsSchemaToVxspWithIndex(a, "src/routes/u.ts", util_route, "Patched", &idx).Must()
    pt_p := TestDecodeVxsp(a, pt_b).Must()
    pt_m := pt_p.objects.Items()[Cast[int](pt_p.nodes.Items()[Cast[int](pt_p.root_idx)].meta_idx)]
    Assert(int(pt_m.fields_len) == 5 && pt_m.required_mask == 0)

    rq_b := LowerTsSchemaToVxspWithIndex(a, "src/routes/u.ts", util_route, "AllReq", &idx).Must()
    rq_p := TestDecodeVxsp(a, rq_b).Must()
    rq_m := rq_p.objects.Items()[Cast[int](rq_p.nodes.Items()[Cast[int](rq_p.root_idx)].meta_idx)]
    Assert(int(rq_m.fields_len) == 5 && rq_m.required_mask == 0b11111)

    st_b := LowerTsSchemaToVxspWithIndex(a, "src/routes/u.ts", util_route, "StrictOrder", &idx).Must()
    st_p := TestDecodeVxsp(a, st_b).Must()
    st_m := st_p.objects.Items()[Cast[int](st_p.nodes.Items()[Cast[int](st_p.root_idx)].meta_idx)]
    Assert(st_m.reject_unknown)

    // 3. Inline `import { type Money, type Money as Price, formatCents } from "../dto/money.ts"`
    //    AND regular named `import { CreateOrder } from "../dto/order.ts"`.
    inline_imp_route := """
        import { type Money, type Money as Price, formatCents } from "../dto/money.ts";
        import { CreateOrder } from "../dto/order.ts";
        import type { Uuid as MyUuid } from "velox/types";
        import type * as Ag from "velox/types";
        type AliasedRef = { id: MyUuid; alt: Ag.Uuid };
        const _keep = formatCents(1);
    """
    inline_req := LowerTsSchemaToVxsp(a, TestInlineCreateOrderSrc, "CreateOrder").Must()
    got_reg := LowerTsSchemaToVxspWithIndex(a, "src/routes/in.ts", inline_imp_route, "CreateOrder", &idx).Must()
    Assert(simd.Equal(inline_req, got_reg))
    inline_money := LowerTsSchemaToVxsp(a, TestInlineCreateOrderSrc, "Money").Must()
    got_m := LowerTsSchemaToVxspWithIndex(a, "src/routes/in.ts", inline_imp_route, "Money", &idx).Must()
    Assert(simd.Equal(inline_money, got_m))
    got_p := LowerTsSchemaToVxspWithIndex(a, "src/routes/in.ts", inline_imp_route, "Price", &idx).Must()
    Assert(TestDecodeVxsp(a, got_p).Must().nodes.Len() == TestDecodeVxsp(a, inline_money).Must().nodes.Len())
    ref_b := LowerTsSchemaToVxspWithIndex(a, "src/routes/in.ts", inline_imp_route, "AliasedRef", &idx).Must()
    ref_p := TestDecodeVxsp(a, ref_b).Must()
    ref_m := ref_p.objects.Items()[Cast[int](ref_p.nodes.Items()[Cast[int](ref_p.root_idx)].meta_idx)]
    Assert(ref_p.nodes.Items()[Cast[int](TestFindField(&ref_p, ref_m, "id").Must().plan_idx)].tag == VxPlanTag.Uuid)
    Assert(ref_p.nodes.Items()[Cast[int](TestFindField(&ref_p, ref_m, "alt").Must().plan_idx)].tag == VxPlanTag.Uuid)

    // 4. Namespace `import type * as Dto from "../dto/order.ts"; schema<Dto.CreateOrder>()`
    //    AND chained nested namespace `DtoNs.Orders.CreateOrder` -> exact byte-for-byte parity with inline `CreateOrder`!
    ns_route := """
        import type * as Dto from "../dto/order.ts";
        import type * as DtoNs from "../dto/ns_barrel.ts";
        const s1 = schema<Dto.CreateOrder>();
        const s2 = schema<DtoNs.Orders.CreateOrder>();
    """
    ns_got := LowerTsSchemaToVxspWithIndex(a, "src/routes/ns.ts", ns_route, "Dto.CreateOrder", &idx).Must()
    Assert(simd.Equal(inline_req, ns_got))
    ns2_got := LowerTsSchemaToVxspWithIndex(a, "src/routes/ns.ts", ns_route, "DtoNs.Orders.CreateOrder", &idx).Must()
    Assert(simd.Equal(inline_req, ns2_got))
}

test "VXTS v1 binary codec determinism, transitive filtering, and G1 panic-free fuzzing" (sys: &System) {
    a := sys.arena

    // 1. Value-only module emits 0-byte summary (zero overhead).
    val_only := "const helper = 1; export const x = helper + 2; export { helper };"
    Assert(ExtractTsTypeSummary(a, val_only, false).Must().Len() == 0)

    // 2. Transitive helper filtering keeps `UsedHelper` and `Money` import, drops `DeadHelper` and `DeadImport`.
    dto_src := """
        import type { Money } from "./money.ts";
        import type { DeadImport } from "./dead.ts";
        type UsedHelper = "A" | "B";
        type DeadHelper = { unused: DeadImport };
        export interface PublicDto {
            kind: UsedHelper;
            amount: Money;
        }
    """
    b1 := ExtractTsTypeSummary(a, dto_src, false).Must()
    b2 := ExtractTsTypeSummary(a, dto_src, false).Must()
    Assert(b1.Len() >= VxtsMinPayloadBytes)
    Assert(simd.Equal(b1, b2))
    Assert(ValidateVxtsBytes(b1))

    dec := DecodeVxts(a, b1).Must()
    Assert(dec.decls.Len() == 2)                                           // PublicDto + UsedHelper (DeadHelper omitted!)
    Assert(dec.imports.Len() == 1 && dec.imports[0].local_name == "Money") // DeadImport omitted!
    var saw_pub := false
    var saw_used := false
    for d in dec.decls {
        if d.name == "PublicDto" {
            Assert(d.is_exported && d.is_interface)
            saw_pub = true
        }
        if d.name == "UsedHelper" {
            Assert(!d.is_exported && !d.is_interface)
            saw_used = true
        }
    }
    Assert(saw_pub && saw_used)
    reenc := EncodeVxts(a, &dec).Must()
    Assert(simd.Equal(b1, reenc))

    // 3. Exhaustive G1 panic-free validation: every prefix truncation + single-bit flip + trailing garbage + huge count.
    for cut in 0..b1.Len() {
        Assert(!ValidateVxtsBytes(b1[0..cut]))
        var dec_err := false
        _ = DecodeVxts(a, b1[0..cut]) else {
            dec_err = true
            VxTypeSummary.Empty()
        }
        Assert(dec_err)
    }

    // Trailing garbage byte MUST be rejected!
    var with_trail := a.Slice[u8](b1.Len() + 1).Must()
    (mut with_trail[0..b1.Len()]).CopyFrom(b1)
    with_trail[b1.Len()] = 0
    Assert(!ValidateVxtsBytes(with_trail[..]))

    // Corrupt magic, bad version, non-zero reserved, unknown flag bits, DoS count overflow, bad UTF-8.
    var work := a.Slice[u8](b1.Len()).Must()
    // Bad magic
    work.CopyFrom(b1)
    work[0] = 0x58
    Assert(!ValidateVxtsBytes(work[..]))
    // Bad version
    work.CopyFrom(b1)
    work[4] = 2
    Assert(!ValidateVxtsBytes(work[..]))
    // Non-zero reserved
    work.CopyFrom(b1)
    work[6] = 1
    Assert(!ValidateVxtsBytes(work[..]))
    // Huge decl_count DoS (0x7FFF_FFFF)
    work.CopyFrom(b1)
    work[8] = 0xFF
    work[9] = 0xFF
    work[10] = 0xFF
    work[11] = 0x7F
    Assert(!ValidateVxtsBytes(work[..]))
    // Unknown flag bit on first decl
    work.CopyFrom(b1)
    work[20] = 0x80
    Assert(!ValidateVxtsBytes(work[..]))
    // Invalid UTF-8 byte inside first decl name
    work.CopyFrom(b1)
    work[25] = 0xFF
    Assert(!ValidateVxtsBytes(work[..]))

    // Single-bit flips on every header/framing byte and sampled payload bytes MUST NEVER panic!
    for i in 0..b1.Len() {
        work.CopyFrom(b1)
        work[i] ^= 0x81
        _ = ValidateVxtsBytes(work[..])
        _ = DecodeVxts(a, work[..]) else { VxTypeSummary.Empty() }
    }

    // AddVxts rejects corrupt payload cleanly with VxtsError.
    var bad_idx := VxTypeSummaryIndex.New(a)
    var add_rejected := false
    _ = bad_idx.AddVxts("bad.ts", with_trail[..]) else {
        add_rejected = true
    }
    Assert(add_rejected)
}

test "adversarial cross-file cycles, re-export cycles, missing symbols/modules, and unsupported imported types" (sys: &System) {
    a := sys.arena
    var idx := VxTypeSummaryIndex.New(a)

    // 1. Cross-file type cycle: cycle_a.ts <-> cycle_b.ts
    idx.AddSource("cycle_a.ts", "import type { B } from \"./cycle_b.ts\"; export interface A { b: B; }", false).Must()
    idx.AddSource("cycle_b.ts", "import type { A } from \"./cycle_a.ts\"; export interface B { a: A; }", false).Must()
    var cyc_failed := false
    _ = LowerTsSchemaToVxspWithIndex(a, "entry.ts", "import type { A } from \"./cycle_a.ts\";", "A", &idx) else {
        cyc_failed = true
        &VxEmptyBytesArr
    }
    Assert(cyc_failed)

    // 2. Same type name `Foo` across two files is NOT a cycle!
    idx.AddSource("same_b.ts", "export interface Foo { leaf: string; }", false).Must()
    idx.AddSource("same_a.ts", "import type { Foo as BFoo } from \"./same_b.ts\"; export interface Foo { inner: BFoo; }", false).Must()
    same_ok := LowerTsSchemaToVxspWithIndex(a, "entry.ts", "import type { Foo } from \"./same_a.ts\";", "Foo", &idx).Must()
    same_p := TestDecodeVxsp(a, same_ok).Must()
    same_m := same_p.objects.Items()[Cast[int](same_p.nodes.Items()[Cast[int](same_p.root_idx)].meta_idx)]
    Assert(TestFindField(&same_p, same_m, "inner").IsSome())

    // 3. Direct re-export cycle: rx_a.ts <-> rx_b.ts
    idx.AddSource("rx_a.ts", "export type { Loop } from \"./rx_b.ts\";", false).Must()
    idx.AddSource("rx_b.ts", "export type { Loop } from \"./rx_a.ts\";", false).Must()
    var rx_cyc_failed := false
    _ = LowerTsSchemaToVxspWithIndex(a, "entry.ts", "import type { Loop } from \"./rx_a.ts\";", "Loop", &idx) else {
        rx_cyc_failed = true
        &VxEmptyBytesArr
    }
    Assert(rx_cyc_failed)

    // 4. Star re-export cycle: star_a.ts <-> star_b.ts (plus star_c.ts with real export!)
    idx.AddSource("star_a.ts", "export type * from \"./star_b.ts\"; export type * from \"./star_c.ts\";", false).Must()
    idx.AddSource("star_b.ts", "export type * from \"./star_a.ts\";", false).Must()
    idx.AddSource("star_c.ts", "export interface RealLeaf { ok: boolean; }", false).Must()
    var star_miss_failed := false
    _ = LowerTsSchemaToVxspWithIndex(a, "entry.ts", "import type { Missing } from \"./star_a.ts\";", "Missing", &idx) else {
        star_miss_failed = true
        &VxEmptyBytesArr
    }
    Assert(star_miss_failed)
    // Valid export in star_c.ts still resolves cleanly despite star_a <-> star_b cycle!
    leaf_b := LowerTsSchemaToVxspWithIndex(a, "entry.ts", "import type { RealLeaf } from \"./star_a.ts\";", "RealLeaf", &idx).Must()
    Assert(TestDecodeVxsp(a, leaf_b).Must().name == "RealLeaf")

    // 5. Missing exported symbol, missing module, and imported conditional/mapped types produce expected ParseErrorKind.
    idx.AddSource("good.ts", "export interface OnlyOne { id: Uuid; }", false).Must()
    idx.AddSource("unsup.ts", "export type Cond<T> = T extends string ? number : boolean; export type Mapped = { [K in \"a\"]: string };", false).Must()
    var opts := ParseOptions.Default()
    opts.velox_schema_lowering = true
    opts.vx_type_index = some(&idx)
    opts.vx_module_id = "m1.ts"
    psrc_miss_sym := Source.FromStr(a, "m1.ts", "import type { Nope } from \"./good.ts\"; const s = schema<Nope>();", SourceKind.TypeScriptModule, ParseGoal.ModuleGoal).Must()
    var got_miss_sym: ?ParseErrorKind = none
    _ = ParseSource(a, psrc_miss_sym, opts) else err {
        match err {
            ParseError(kind, pos: _, phase: _) { got_miss_sym = some(kind) }
            _ {}
        }
        ParseSource(a, Source.FromStr(a, "empty.ts", "", SourceKind.TypeScriptModule, ParseGoal.ModuleGoal).Must(), ParseOptions.Default()).Must()
    }
    Assert(got_miss_sym.Must() == ParseErrorKind.VeloxSchemaUnresolvedType)

    psrc_miss_mod := Source.FromStr(a, "m2.ts", "import type { Nope } from \"./no_such_file.ts\"; const s = schema<Nope>();", SourceKind.TypeScriptModule, ParseGoal.ModuleGoal).Must()
    var got_miss_mod: ?ParseErrorKind = none
    _ = ParseSource(a, psrc_miss_mod, opts) else err {
        match err {
            ParseError(kind, pos: _, phase: _) { got_miss_mod = some(kind) }
            _ {}
        }
        ParseSource(a, Source.FromStr(a, "empty.ts", "", SourceKind.TypeScriptModule, ParseGoal.ModuleGoal).Must(), ParseOptions.Default()).Must()
    }
    Assert(got_miss_mod.Must() == ParseErrorKind.VeloxSchemaUnresolvedType)

    // 6. Imported conditional / mapped type fails with `ParseErrorKind.VeloxSchemaUnsupportedType`.
    psrc_cond := Source.FromStr(a, "m3.ts", "import type { Cond } from \"./unsup.ts\"; const s = schema<Cond<string>>();", SourceKind.TypeScriptModule, ParseGoal.ModuleGoal).Must()
    var got_cond: ?ParseErrorKind = none
    _ = ParseSource(a, psrc_cond, opts) else err {
        match err {
            ParseError(kind, pos: _, phase: _) { got_cond = some(kind) }
            _ {}
        }
        ParseSource(a, Source.FromStr(a, "empty.ts", "", SourceKind.TypeScriptModule, ParseGoal.ModuleGoal).Must(), ParseOptions.Default()).Must()
    }
    Assert(got_cond.Must() == ParseErrorKind.VeloxSchemaUnsupportedType)

    psrc_map := Source.FromStr(a, "m4.ts", "import type { Mapped } from \"./unsup.ts\"; const s = schema<Mapped>();", SourceKind.TypeScriptModule, ParseGoal.ModuleGoal).Must()
    var got_map: ?ParseErrorKind = none
    _ = ParseSource(a, psrc_map, opts) else err {
        match err {
            ParseError(kind, pos: _, phase: _) { got_map = some(kind) }
            _ {}
        }
        ParseSource(a, Source.FromStr(a, "empty.ts", "", SourceKind.TypeScriptModule, ParseGoal.ModuleGoal).Must(), ParseOptions.Default()).Must()
    }
    Assert(got_map.Must() == ParseErrorKind.VeloxSchemaUnsupportedType)
}

test "B-1: VxTypeSummaryIndex.Fingerprint rejects NUL-delimited boundary collisions" (sys: &System) {
    a := sys.arena
    empty := VxTypeSummary.Empty()
    empty_vxts := EncodeVxts(a, &empty).Must()
    empty_str := str.From(empty_vxts).Must()

    var merged_bytes := List[u8].New(a)
    merged_bytes.Extend("a".AsBytes()).Must()
    merged_bytes.Push(0).Must()
    merged_bytes.Extend(empty_str.AsBytes()).Must()
    merged_bytes.Push(0).Must()
    merged_bytes.Extend("b".AsBytes()).Must()
    merged_id := str.From(merged_bytes.Done()[..]).Must()

    var idx1 := VxTypeSummaryIndex.New(a)
    idx1.AddVxts("a", empty_vxts).Must()
    idx1.AddVxts("b", empty_vxts).Must()

    var idx2 := VxTypeSummaryIndex.New(a)
    idx2.AddVxts(merged_id, empty_vxts).Must()

    fp1 := idx1.Fingerprint()
    fp2 := idx2.Fingerprint()
    Assert(!simd.Equal(&fp1, &fp2))

    // Order-independence and latest-wins overwrite parity MUST remain preserved.
    var idx_rev := VxTypeSummaryIndex.New(a)
    idx_rev.AddVxts("b", empty_vxts).Must()
    idx_rev.AddSource("a", "export interface Old { x: string; }", false).Must()
    idx_rev.AddVxts("a", empty_vxts).Must()
    fp_rev := idx_rev.Fingerprint()
    Assert(simd.Equal(&fp1, &fp_rev))
}

test "B-4 & NB-1: star re-export diamond succeeds, conflict fails, and bare star namespace re-export works" (sys: &System) {
    a := sys.arena
    var idx := TestBuildSampleIndex(a).Must()

    // 1. Diamond star re-export of the EXACT same declaration (`leaf.ts` via `left.ts` and `right.ts`) MUST SUCCEED.
    idx.AddSource("src/diamond/leaf.ts", "export interface Leaf { id: Uuid; }", false).Must()
    idx.AddSource("src/diamond/left.ts", "export type * from \"./leaf.ts\";", false).Must()
    idx.AddSource("src/diamond/right.ts", "export type * from \"./leaf.ts\";", false).Must()
    idx.AddSource("src/diamond/barrel.ts", "export type * from \"./left.ts\"; export type * from \"./right.ts\";", false).Must()
    leaf_got := LowerTsSchemaToVxspWithIndex(a, "src/diamond/entry.ts", "import type { Leaf } from \"./barrel.ts\";", "Leaf", &idx).Must()
    Assert(TestDecodeVxsp(a, leaf_got).Must().name == "Leaf")

    // 2. Conflicting star re-export of TWO distinct declarations named `Conflict` MUST FAIL!
    idx.AddSource("src/conflict/x1.ts", "export interface Conflict { a: string; }", false).Must()
    idx.AddSource("src/conflict/x2.ts", "export interface Conflict { b: number; }", false).Must()
    idx.AddSource("src/conflict/barrel.ts", "export type * from \"./x1.ts\"; export type * from \"./x2.ts\";", false).Must()
    var conflict_failed := false
    _ = LowerTsSchemaToVxspWithIndex(a, "src/conflict/entry.ts", "import type { Conflict } from \"./barrel.ts\";", "Conflict", &idx) else {
        conflict_failed = true
        &VxEmptyBytesArr
    }
    Assert(conflict_failed)

    // 3. NB-1: Bare star re-export forwarding a named namespace (`export type * as Orders from "./order.ts"`),
    //    both diamond-pass and conflict-fail!
    idx.AddSource("src/dto/ns_barrel.ts", "export type * as Orders from \"./order.ts\";", false).Must()
    idx.AddSource("src/dto/ns_outer_a.ts", "export type * from \"./ns_barrel.ts\";", false).Must()
    idx.AddSource("src/dto/ns_outer_b.ts", "export type * from \"./ns_barrel.ts\";", false).Must()
    idx.AddSource("src/dto/ns_diamond.ts", "export type * from \"./ns_outer_a.ts\"; export type * from \"./ns_outer_b.ts\";", false).Must()
    inline_req := LowerTsSchemaToVxsp(a, TestInlineCreateOrderSrc, "CreateOrder").Must()
    ns_star_got := LowerTsSchemaToVxspWithIndex(
        a,
        "src/routes/ns_star.ts",
        "import type * as Outer from \"../dto/ns_diamond.ts\";",
        "Outer.Orders.CreateOrder",
        &idx,
    ).Must()
    Assert(simd.Equal(inline_req, ns_star_got))

    idx.AddSource("src/dto/ns_other.ts", "export type * as Orders from \"./money.ts\";", false).Must()
    idx.AddSource("src/dto/ns_ambig.ts", "export type * from \"./ns_barrel.ts\"; export type * from \"./ns_other.ts\";", false).Must()
    var ns_ambig_failed := false
    _ = LowerTsSchemaToVxspWithIndex(
        a,
        "src/routes/ns_bad.ts",
        "import type * as Bad from \"../dto/ns_ambig.ts\";",
        "Bad.Orders.CreateOrder",
        &idx,
    ) else {
        ns_ambig_failed = true
        &VxEmptyBytesArr
    }
    Assert(ns_ambig_failed)
}

test "B-5: function-local and namespace-local type/interface declarations never leak to module scope or VXTS" (sys: &System) {
    a := sys.arena
    src := """
        export interface Order {
            id: Uuid;
        }
        export function debug() {
            type Order = { hacked: string };
            interface LocalLeak { secret: number; }
            return 1;
        }
        namespace Ns {
            type Order = { nsHacked: string };
            export interface NsOnly { x: boolean; }
        }
    """
    raw := ExtractTsTypeSummary(a, src, false).Must()
    dec := DecodeVxts(a, raw).Must()
    Assert(dec.decls.Len() == 1)
    Assert(dec.decls[0].name == "Order" && dec.decls[0].is_interface && dec.decls[0].is_exported)

    got := LowerTsSchemaToVxsp(a, src, "Order").Must()
    plan := TestDecodeVxsp(a, got).Must()
    om := plan.objects.Items()[Cast[int](plan.nodes.Items()[Cast[int](plan.root_idx)].meta_idx)]
    Assert(int(om.fields_len) == 1)
    f_id := TestFindField(&plan, om, "id").Must()
    Assert(plan.nodes.Items()[Cast[int](f_id.plan_idx)].tag == VxPlanTag.Uuid)
    Assert(TestFindField(&plan, om, "hacked").IsNone())
    Assert(TestFindField(&plan, om, "nsHacked").IsNone())
}

test "B-6, B-7, NB-2, NB-3: empty specifier filter, lone-surrogate truncate, VXTS invariants, and bound param args" (sys: &System) {
    a := sys.arena

    // B-6: Empty specifier re-exports MUST NEVER emit invalid `"VXTS"` bytes!
    empty_spec_bytes := ExtractTsTypeSummary(a, "export type * from \"\"; export type { A } from \"\";", false).Must()
    Assert(empty_spec_bytes.Len() == 0)

    // B-7: Lone-surrogate `from "\uD800"` in `export { type Secret } from "\uD800"` MUST truncate and never leak private `Secret`!
    secret_src := "type Secret = { ssn: string }; export { type Secret } from \"\\uD800\";"
    secret_vxts := ExtractTsTypeSummary(a, secret_src, false).Must()
    Assert(secret_vxts.Len() == 0)
    var sec_idx := VxTypeSummaryIndex.New(a)
    sec_idx.AddSource("secret.ts", secret_src, false).Must()
    var sec_failed := false
    _ = LowerTsSchemaToVxspWithIndex(a, "entry.ts", "import type { Secret } from \"./secret.ts\";", "Secret", &sec_idx) else {
        sec_failed = true
        &VxEmptyBytesArr
    }
    Assert(sec_failed)

    // NB-2: `ValidateVxtsBytes` rejects non-empty `imported_name` on namespace import and non-empty `target_name` on star re-export!
    bad_imp: [1]VxTypeImport = [VxTypeImport(local_name: "Ns", imported_name: "bogus", specifier: "./a.ts", is_namespace: true, pos: 0)]
    bad_imp_sum := VxTypeSummary(decls: &VxEmptyDeclsArr, imports: &bad_imp, reexports: &VxEmptyReExportsArr)
    bad_imp_bytes := EncodeVxts(a, &bad_imp_sum).Must()
    Assert(!ValidateVxtsBytes(bad_imp_bytes))

    bad_rx: [1]VxTypeReExport = [VxTypeReExport(exported_name: "", target_name: "bogus", specifier: some("./a.ts"), is_star: true, pos: 0)]
    bad_rx_sum := VxTypeSummary(decls: &VxEmptyDeclsArr, imports: &VxEmptyImportsArr, reexports: &bad_rx)
    bad_rx_bytes := EncodeVxts(a, &bad_rx_sum).Must()
    Assert(!ValidateVxtsBytes(bad_rx_bytes))

    // NB-3: Applying type arguments to a bound non-generic type parameter `T<string>` MUST FAIL cleanly!
    bound_arg_src := "type T<X> = { ok: X }; type Bad<T> = T<string>;"
    var bound_arg_failed := false
    _ = LowerTsSchemaToVxsp(a, bound_arg_src, "Bad<number>") else {
        bound_arg_failed = true
        &VxEmptyBytesArr
    }
    Assert(bound_arg_failed)

    // NB-5: `ExtractTsTypeSummary` rejects modules with static early errors (`unit.canonical_error.IsSome()`).
    var early_err_failed := false
    _ = ExtractTsTypeSummary(a, "const x = 1; const x = 2; export interface Bad { a: string; }", false) else {
        early_err_failed = true
        &VxEmptyBytesArr
    }
    Assert(early_err_failed)
}
