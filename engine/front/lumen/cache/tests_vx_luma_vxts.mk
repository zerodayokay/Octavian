import lumen
import lumen.verify
import oct_base.bits
import prism
import prism.ts
import std.hash
import std.simd

// Tests for embedded `"VXTS"` v1 TypeSummary inside `"LUMA"` module envelopes,
// offline `CompileToLumaWithTypeIndex` round-trip, optional type summaries, cache key invalidation,
// and G1 panic-free validation of corrupt/truncated/oversized `"VXTS"` frames inside `"LUMA"`.

ResealVxtsLuma(buf: mut []u8) {
    body := buf.Len() - TrailerBytes
    sum := hash.Blake3(buf[0..body])
    (mut buf[body..]).CopyFrom(&sum)
}

test "LUMA embedded VXTS round-trip, ExtractLumaTypeSummary, CompileToLumaWithTypeIndex, and cache key invalidation" (sys: &System) {
    a := sys.arena
    b: BuildId = [0x61; 32]
    jsx := ts.JsxOptions.Default()

    money_src := "export interface Money { cents: IntRange<1, 100000>; }"
    order_src := """
        import type { Money } from "./money.ts";
        type Currency = "USD" | "EUR";
        export interface CreateOrder {
            customerId: Uuid;
            currency: Currency;
            total: Money;
        }
    """
    barrel_src := "export type * from \"./order.ts\";"
    route_src := """
        import type { CreateOrder } from "../dto/index.ts";
        function schema(d) { return d; }
        export const s = schema<CreateOrder>();
    """

    // 1. Compile DTO modules to `"LUMA"` with `velox_schema_lowering = true` -> `"VXTS"` embedded!
    luma_money := CompileToLumaWithSchemaLowering(a, "src/dto/money.ts", money_src, true, jsx, true, &b, 64).Must()
    luma_order := CompileToLumaWithSchemaLowering(a, "src/dto/order.ts", order_src, true, jsx, true, &b, 64).Must()
    luma_barrel := CompileToLumaWithSchemaLowering(a, "src/dto/index.ts", barrel_src, true, jsx, true, &b, 64).Must()

    // Extract verified `"VXTS"` bytes directly from each `"LUMA"` envelope!
    vxts_money := ExtractLumaTypeSummary(luma_money).Must().Must()
    vxts_order := ExtractLumaTypeSummary(luma_order).Must().Must()
    vxts_barrel := ExtractLumaTypeSummary(luma_barrel).Must().Must()
    Assert(prism.ValidateVxtsBytes(vxts_money))
    Assert(prism.ValidateVxtsBytes(vxts_order))
    Assert(prism.ValidateVxtsBytes(vxts_barrel))

    // All DTO `"LUMA"` envelopes still pass VerifyLumaWithBuild and LoadModule + LV1-LV15!
    hdr_ord := VerifyLumaWithBuild(luma_order, some(&b)).Must()
    Assert(hdr_ord.is_module && hdr_ord.function_count >= 1)
    var sess := TestSessionAtoms.New(a, 5000)
    var sink_ord := ImagesFrom(a, 100)
    cm_ord := LoadModule(a, luma_order, none, &b, mut sink_ord, mut sess).Must().Must()
    var v := verify.Verifier.New(a)
    lim_ord := verify.Limits(intrinsics: 64, runtime_fns: 0, messages: lumen.MessageCount, module_vars: cm_ord.module_var_count)
    for i in 0..sink_ord.recs.Len() {
        verify.Verify(mut v, &sink_ord.recs.Items()[i], &lim_ord, &sink_ord).Must()
    }

    // 2. Register extracted `"VXTS"` summaries in `VxTypeSummaryIndex` and compile `route.ts` to `"LUMA"`!
    var idx := prism.VxTypeSummaryIndex.New(a)
    idx.AddVxts("src/dto/money.ts", vxts_money).Must()
    idx.AddVxts("src/dto/order.ts", vxts_order).Must()
    idx.AddVxts("src/dto/index.ts", vxts_barrel).Must()

    luma_route := CompileToLumaWithTypeIndex(a, "src/routes/order.ts", route_src, true, jsx, &idx, &b, 64).Must()
    hdr_route := VerifyLumaWithBuild(luma_route, some(&b)).Must()
    Assert(hdr_route.is_module)
    // Route module exports only `const s` (no TS types) -> ExtractLumaTypeSummary is `none`!
    Assert(ExtractLumaTypeSummary(luma_route).Must().IsNone())

    // Verify route `"LUMA"` reloads and passes LV1-LV15 AND contains exact expected `"VXSP"` Base64 atom!
    inline_equiv := """
        interface Money { cents: IntRange<1, 100000>; }
        type Currency = "USD" | "EUR";
        interface CreateOrder {
            customerId: Uuid;
            currency: Currency;
            total: Money;
        }
    """
    exp_b64 := prism.LowerTsSchemaToVxspBase64(a, inline_equiv, "CreateOrder").Must()
    var sess2 := TestSessionAtoms.New(a, 8000)
    var sink_route := ImagesFrom(a, 300)
    cm_route := LoadModule(a, luma_route, none, &b, mut sink_route, mut sess2).Must().Must()
    lim_route := verify.Limits(intrinsics: 64, runtime_fns: 0, messages: lumen.MessageCount, module_vars: cm_route.module_var_count)
    for i in 0..sink_route.recs.Len() {
        verify.Verify(mut v, &sink_route.recs.Items()[i], &lim_route, &sink_route).Must()
    }
    var found_b64 := false
    for ent in sess2.entries.Items() {
        if simd.Equal(ent, exp_b64.AsBytes()) {
            found_b64 = true
            break
        }
    }
    Assert(found_b64)

    // 3. `velox_schema_lowering == false` and script envelopes emit NO `"VXTS"`.
    luma_off := CompileToLumaWithSchemaLowering(a, "src/dto/order.ts", order_src, true, jsx, false, &b, 64).Must()
    Assert(ExtractLumaTypeSummary(luma_off).Must().IsNone())
    luma_scr := CompileToLumaWithBuild(a, "s.js", "1 + 2;", false, jsx, &b, 64).Must()
    Assert(ExtractLumaTypeSummary(luma_scr).Must().IsNone())

    // 4. Updating `src/dto/money.ts` in `idx` invalidates `route.ts`'s `"LUMA"` cache key!
    money_v2 := "export interface Money { cents: IntRange<1, 999999>; note: string; }"
    idx.AddSource("src/dto/money.ts", money_v2, false).Must()
    luma_route_v2 := CompileToLumaWithTypeIndex(a, "src/routes/order.ts", route_src, true, jsx, &idx, &b, 64).Must()
    hdr_route_v2 := VerifyLumaWithBuild(luma_route_v2, some(&b)).Must()
    Assert(!simd.Equal(&hdr_route.key, &hdr_route_v2.key))
}

test "G1 panic-free rejection of corrupt, truncated, oversized, and trailing VXTS inside LUMA" (sys: &System) {
    a := sys.arena
    b: BuildId = [0x77; 32]
    jsx := ts.JsxOptions.Default()

    dto_src := "export interface Order { id: Uuid; count: Int; }"
    base := CompileToLumaWithSchemaLowering(a, "dto.ts", dto_src, true, jsx, true, &b, 64).Must()
    hdr := VerifyLumaWithBuild(base, some(&b)).Must()
    vxts := ExtractLumaTypeSummary(base).Must().Must()
    Assert(vxts.Len() >= 20)

    mod_len := Cast[int](hdr.module_section_bytes)
    mod_off := base.Len() - TrailerBytes - mod_len
    vxts_len_off := base.Len() - TrailerBytes - vxts.Len() - 4
    vxts_off := base.Len() - TrailerBytes - vxts.Len()

    // Verify exact layout offsets before mutating.
    Assert(Cast[int](bits.ReadU32LE(base, vxts_len_off).Must()) == vxts.Len())
    Assert(base[vxts_off] == 0x56 && base[vxts_off + 1] == 0x58 && base[vxts_off + 2] == 0x54 && base[vxts_off + 3] == 0x53)

    var work := a.Slice[u8](base.Len()).Must()

    // 1. Corrupt `"VXTS"` magic inside re-sealed `"LUMA"` -> CorruptPayload!
    work.CopyFrom(base)
    work[vxts_off] = 0x58
    ResealVxtsLuma(mut work[..])
    var rej1 := false
    _ = VerifyLumaWithBuild(work[..], some(&b)) else err {
        rej1 = err.kind == LumaErrorKind.CorruptPayload
        hdr
    }
    Assert(rej1)
    var rej1_ex := false
    _ = ExtractLumaTypeSummary(work[..]) else err {
        rej1_ex = err.kind == LumaErrorKind.CorruptPayload
        none
    }
    Assert(rej1_ex)

    // 2. Bad `"VXTS"` version inside re-sealed `"LUMA"` -> CorruptPayload!
    work.CopyFrom(base)
    work[vxts_off + 4] = 9
    ResealVxtsLuma(mut work[..])
    var rej2 := false
    _ = ExtractLumaTypeSummary(work[..]) else err {
        rej2 = err.kind == LumaErrorKind.CorruptPayload
        none
    }
    Assert(rej2)

    // 3. `vxts_len == 0` with `LumaModFlagHasVxts` set -> CorruptPayload!
    work.CopyFrom(base)
    _ = bits.WriteU32LE(mut work[..], vxts_len_off, 0)
    ResealVxtsLuma(mut work[..])
    var rej3 := false
    _ = ExtractLumaTypeSummary(work[..]) else err {
        rej3 = err.kind == LumaErrorKind.CorruptPayload
        none
    }
    Assert(rej3)

    // 4. Oversized `vxts_len` (`VxtsMaxBytes + 1` and `vxts.Len() + 1`) -> CorruptPayload!
    work.CopyFrom(base)
    _ = bits.WriteU32LE(mut work[..], vxts_len_off, Trunc[u32](Cast[u64](prism.VxtsMaxBytes + 1)))
    ResealVxtsLuma(mut work[..])
    var rej4 := false
    _ = ExtractLumaTypeSummary(work[..]) else err {
        rej4 = err.kind == LumaErrorKind.CorruptPayload
        none
    }
    Assert(rej4)

    // 5. Unknown `mod_sec` flag bit (`1 << 2`) -> CorruptPayload!
    work.CopyFrom(base)
    old_flags := bits.ReadU32LE(base, mod_off + 4).Must()
    _ = bits.WriteU32LE(mut work[..], mod_off + 4, old_flags | (u32(1) << 2))
    ResealVxtsLuma(mut work[..])
    var rej5 := false
    _ = VerifyLumaWithBuild(work[..], some(&b)) else err {
        rej5 = err.kind == LumaErrorKind.CorruptPayload
        hdr
    }
    Assert(rej5)

    // 6. Truncated `"VXTS"` inside `"LUMA"` (reduce `mod_sec_len` by 1 and trim 1 byte before trailer, reseal).
    var trunc_buf := a.Slice[u8](base.Len() - 1).Must()
    body_new := trunc_buf.Len() - TrailerBytes
    (mut trunc_buf[0..body_new]).CopyFrom(base[0..body_new])
    _ = bits.WriteU32LE(mut trunc_buf[..], OffModSecLen, Trunc[u32](Cast[u64](mod_len - 1)))
    ResealVxtsLuma(mut trunc_buf[..])
    var rej6 := false
    _ = ExtractLumaTypeSummary(trunc_buf[..]) else err {
        rej6 = err.kind == LumaErrorKind.CorruptPayload
        none
    }
    Assert(rej6)

    // 7. Trailing garbage byte after `"VXTS"` inside `mod_sec` -> CorruptPayload!
    var extra_buf := a.Slice[u8](base.Len() + 1).Must()
    old_body := base.Len() - TrailerBytes
    (mut extra_buf[0..old_body]).CopyFrom(base[0..old_body])
    extra_buf[old_body] = 0xAA
    _ = bits.WriteU32LE(mut extra_buf[..], OffModSecLen, Trunc[u32](Cast[u64](mod_len + 1)))
    ResealVxtsLuma(mut extra_buf[..])
    var rej7 := false
    _ = ExtractLumaTypeSummary(extra_buf[..]) else err {
        rej7 = err.kind == LumaErrorKind.CorruptPayload
        none
    }
    Assert(rej7)

    // 8. Clear `LumaModFlagHasVxts` while leaving `"VXTS"` bytes behind -> trailing bytes rejected as CorruptPayload!
    work.CopyFrom(base)
    _ = bits.WriteU32LE(mut work[..], mod_off + 4, old_flags & ~LumaModFlagHasVxts)
    ResealVxtsLuma(mut work[..])
    var rej8 := false
    _ = VerifyLumaWithBuild(work[..], some(&b)) else err {
        rej8 = err.kind == LumaErrorKind.CorruptPayload
        hdr
    }
    Assert(rej8)
}

test "B-1 & B-6: cache.KeyOf separates vx_type_index/vx_module_id and empty-specifier LUMA compiles cleanly" (sys: &System) {
    a := sys.arena
    b: BuildId = [0x51; 32]
    jsx := ts.JsxOptions.Default()

    var idx := prism.VxTypeSummaryIndex.New(a)
    idx.AddSource("m.ts", "export interface M { x: string; }", false).Must()

    // B-1a: `vx_module_id` + `source` boundary MUST NOT collide via NUL byte!
    var o1 := prism.ParseOptions.Default()
    o1.velox_schema_lowering = true
    o1.vx_type_index = some(&idx)
    o1.vx_module_id = "a"

    var m2 := List[u8].New(a)
    m2.Push(0x61).Must()
    m2.Push(0).Must()
    m2.Push(0x62).Must()
    var o2 := prism.ParseOptions.Default()
    o2.velox_schema_lowering = true
    o2.vx_type_index = some(&idx)
    o2.vx_module_id = str.From(m2.Done()[..]).Must()

    k1 := KeyOf("b".AsBytes(), prism.SourceKind.TypeScriptModule, prism.ParseGoal.ModuleGoal, &o1, &prism.VxNoTypeDeps, &b)
    k2 := KeyOf("".AsBytes(), prism.SourceKind.TypeScriptModule, prism.ParseGoal.ModuleGoal, &o2, &prism.VxNoTypeDeps, &b)
    Assert(!simd.Equal(&k1, &k2))

    // B-1b: OptionBits MUST include `Bit(opts.vx_type_index.IsSome(), 13)`.
    var o_none := prism.ParseOptions.Default()
    o_none.velox_schema_lowering = false
    var o_some := prism.ParseOptions.Default()
    o_some.velox_schema_lowering = false
    o_some.vx_type_index = some(&idx)
    kn := KeyOf("const x = 1;".AsBytes(), prism.SourceKind.TypeScriptModule, prism.ParseGoal.ModuleGoal, &o_none, &prism.VxNoTypeDeps, &b)
    ks := KeyOf("const x = 1;".AsBytes(), prism.SourceKind.TypeScriptModule, prism.ParseGoal.ModuleGoal, &o_some, &prism.VxNoTypeDeps, &b)
    Assert(!simd.Equal(&kn, &ks))

    // B-6: `export type * from "";` compiles to valid `"LUMA"` with `ExtractLumaTypeSummary == none` (not OutOfMemory!).
    luma_empty_spec := CompileToLumaWithSchemaLowering(a, "empty_spec.ts", "export type * from \"\";", true, jsx, true, &b, 64).Must()
    _ = VerifyLumaWithBuild(luma_empty_spec, some(&b)).Must()
    Assert(ExtractLumaTypeSummary(luma_empty_spec).Must().IsNone())
}
