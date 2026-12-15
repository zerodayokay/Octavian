// Schema extraction and named field projection:
// Phase-A single-unit Prism `schema<T>()` and `route.*<Req, Res>(...)` `"VXSP"` v1 lowering.

// Test-only `"VXSP"` v1 binary decoder mirroring Velox `core/vx_base/shape_plan.mk` (`DecodeShapePlan`)
// byte-for-byte so every emitted plan is validated end-to-end against Velox's exact wire contract.
struct TestBinCur {
    data: []u8
    pos: int
}

TestBinCur.U8(mut self): ?u8 {
    if self.pos >= self.data.Len() { return none }
    b := self.data[self.pos]
    self.pos += 1
    return some(b)
}

TestBinCur.U16(mut self): ?u16 {
    if self.pos + 2 > self.data.Len() { return none }
    b0 := u16(self.data[self.pos])
    b1 := u16(self.data[self.pos + 1])
    self.pos += 2
    return some(b0 | (b1 << 8))
}

TestBinCur.U32(mut self): ?u32 {
    if self.pos + 4 > self.data.Len() { return none }
    b0 := u32(self.data[self.pos])
    b1 := u32(self.data[self.pos + 1])
    b2 := u32(self.data[self.pos + 2])
    b3 := u32(self.data[self.pos + 3])
    self.pos += 4
    return some(b0 | (b1 << 8) | (b2 << 16) | (b3 << 24))
}

TestBinCur.U64(mut self): ?u64 {
    lo := self.U32() else { return none }
    hi := self.U32() else { return none }
    return some(u64(lo) | (u64(hi) << 32))
}

TestBinCur.Str(mut self, a: &Arena): ?str from a {
    n := Cast[int](self.U32() else { return none })
    if n < 0 || self.pos + n > self.data.Len() { return none }
    s := str.From(self.data[self.pos..self.pos + n]) else { return none }
    self.pos += n
    dup := a.Dup(s) else { return none }
    return some(dup)
}

TestTagFromU8(b: u8): ?VxPlanTag {
    if b == VxPlanTagCodeNull { return some(VxPlanTag.Null) }
    if b == VxPlanTagCodeBool { return some(VxPlanTag.Bool) }
    if b == VxPlanTagCodeI64 { return some(VxPlanTag.I64) }
    if b == VxPlanTagCodeF64 { return some(VxPlanTag.F64) }
    if b == VxPlanTagCodeStr { return some(VxPlanTag.Str) }
    if b == VxPlanTagCodeBytes { return some(VxPlanTag.Bytes) }
    if b == VxPlanTagCodeUuid { return some(VxPlanTag.Uuid) }
    if b == VxPlanTagCodeEmail { return some(VxPlanTag.Email) }
    if b == VxPlanTagCodeIsoDate { return some(VxPlanTag.IsoDate) }
    if b == VxPlanTagCodeUrl { return some(VxPlanTag.Url) }
    if b == VxPlanTagCodeRegexStr { return some(VxPlanTag.RegexStr) }
    if b == VxPlanTagCodeEnumStr { return some(VxPlanTag.EnumStr) }
    if b == VxPlanTagCodeArray { return some(VxPlanTag.Array) }
    if b == VxPlanTagCodeTuple { return some(VxPlanTag.Tuple) }
    if b == VxPlanTagCodeObject { return some(VxPlanTag.Object) }
    if b == VxPlanTagCodeDiscrimUnion { return some(VxPlanTag.DiscrimUnion) }
    if b == VxPlanTagCodeNullable { return some(VxPlanTag.Nullable) }
    if b == VxPlanTagCodeOptional { return some(VxPlanTag.Optional) }
    if b == VxPlanTagCodeAnyJson { return some(VxPlanTag.AnyJson) }
    return none
}

TestDecodeVxsp(a: &Arena, data: []u8): ?VxShapePlan from a {
    if data.Len() < 8 { return none }
    if data[0] != VxspMagicByteV || data[1] != VxspMagicByteX || data[2] != VxspMagicByteS || data[3] != VxspMagicByteP {
        return none
    }
    var cur := TestBinCur(data: data, pos: 4)
    ver := cur.U16() else { return none }
    if ver != VxspFormatVersion { return none }
    res := cur.U16() else { return none }
    if res != VxspReservedHeader { return none }
    name := cur.Str(a) else { return none }
    root_idx := cur.U32() else { return none }
    nc := Cast[int](cur.U32() else { return none })
    fc := Cast[int](cur.U32() else { return none })
    oc := Cast[int](cur.U32() else { return none })
    ec := Cast[int](cur.U32() else { return none })
    ac := Cast[int](cur.U32() else { return none })

    var plan := VxShapePlan.New(a, name)
    plan.root_idx = root_idx
    for _ in 0..nc {
        tag := TestTagFromU8(cur.U8() else { return none }) else { return none }
        flags := cur.U32() else { return none }
        min_i := Trunc[i64](cur.U64() else { return none })
        max_i := Trunc[i64](cur.U64() else { return none })
        min_f := f64.FromBits(cur.U64() else { return none })
        max_f := f64.FromBits(cur.U64() else { return none })
        min_l := cur.U32() else { return none }
        max_l := cur.U32() else { return none }
        min_b := cur.U32() else { return none }
        max_b := cur.U32() else { return none }
        child_i := cur.U32() else { return none }
        meta_i := cur.U32() else { return none }
        str_s := cur.U32() else { return none }
        str_l := cur.U32() else { return none }
        pat := cur.Str(a) else { return none }
        plan.nodes.Push(VxPlanNode(
            tag: tag,
            flags: flags,
            min_i64: min_i,
            max_i64: max_i,
            min_f64: min_f,
            max_f64: max_f,
            min_len: min_l,
            max_len: max_l,
            min_bytes: min_b,
            max_bytes: max_b,
            child_idx: child_i,
            meta_idx: meta_i,
            str_start: str_s,
            str_len: str_l,
            pattern: pat,
        )) else { return none }
    }
    for _ in 0..fc {
        fn_name := cur.Str(a) else { return none }
        atom := cur.U32() else { return none }
        pidx := cur.U32() else { return none }
        slot := cur.U16() else { return none }
        req := (cur.U8() else { return none }) != 0
        plan.plan_fields.Push(VxPlanField(
            name_utf8: fn_name,
            atom_id: atom,
            plan_idx: pidx,
            slot_offset: slot,
            required: req,
        )) else { return none }
    }
    for _ in 0..oc {
        fs := cur.U32() else { return none }
        fl := cur.U16() else { return none }
        rej := (cur.U8() else { return none }) != 0
        rmask := cur.U64() else { return none }
        sid := cur.U32() else { return none }
        plan.objects.Push(VxPlanObjectMeta(
            fields_start: fs,
            fields_len: fl,
            required_mask: rmask,
            reject_unknown: rej,
            oct_shape_id: sid,
        )) else { return none }
    }
    for _ in 0..ec {
        ev := cur.Str(a) else { return none }
        plan.enum_values.Push(ev) else { return none }
    }
    for _ in 0..ac {
        tv := cur.Str(a) else { return none }
        pidx := cur.U32() else { return none }
        plan.union_arms.Push(VxPlanUnionArm(tag_value: tv, plan_idx: pidx)) else { return none }
    }
    if cur.pos != data.Len() { return none }
    return some(plan)
}

TestFindField(plan: &VxShapePlan, meta: VxPlanObjectMeta, name: str): ?VxPlanField from plan {
    s := Cast[int](meta.fields_start)
    n := int(meta.fields_len)
    for i in 0..n {
        f := plan.plan_fields.Items()[s + i]
        if f.name_utf8 == name {
            return some(f)
        }
    }
    return none
}

TestParseVxUnit(a: &Arena, text: str, enabled: bool): SourceTooLarge|ParseResultError!ParseUnit from a {
    src := try Source.FromStr(a, "app.ts", text, SourceKind.TypeScriptModule, ParseGoal.ModuleGoal)
    var opts := ParseOptions.Default()
    opts.velox_schema_lowering = enabled
    return try ParseSource(a, src, opts)
}

TestLowerMustFail(a: &Arena, src: str, expr: str): bool {
    _ = LowerTsSchemaToVxsp(a, src, expr) else {
        return true
    }
    return false
}

TestParseVxErrorKind(a: &Arena, src: str): ?ParseErrorKind {
    _ = TestParseVxUnit(a, src, true) else err {
        match err {
            ParseError(kind, pos: _, phase: _) { return some(kind) }
            _ { return none }
        }
    }
    return none
}

test "CreateOrder, CreateOrderStrict, and OrderReceipt lower to exact VXSP v1 binary" (sys: &System) {
    a := sys.arena
    src := """
        import type { Uuid, IsoDate, Int, IntRange, MinLen, MaxLen, MinBytes, MaxBytes, Strict } from "velox/types";
        export interface OrderItem {
            sku: MinLen<2> & MaxLen<32>;
            qty: IntRange<1, 500>;
        }
        export interface CreateOrder {
            customerId: Uuid;
            currency: "USD" | "EUR" | "GBP";
            couponCode?: MinLen<3> & MaxLen<12>;
            note?: MinLen<1> & MaxLen<4> & MinBytes<1> & MaxBytes<8>;
            items: OrderItem[] & MinLen<1> & MaxLen<100>;
        }
        export type CreateOrderStrict = Strict<CreateOrder>;
        export interface OrderReceipt {
            orderId: Uuid;
            status: "accepted" | "queued";
            totalCents: Int;
            createdAt: IsoDate;
        }
    """

    bytes := LowerTsSchemaToVxsp(a, src, "CreateOrder") else {
        Assert(false)
        return
    }
    plan := TestDecodeVxsp(a, bytes).Must()
    Assert(plan.name == "CreateOrder")
    root := plan.nodes.Items()[Cast[int](plan.root_idx)]
    Assert(root.tag == VxPlanTag.Object)
    meta := plan.objects.Items()[Cast[int](root.meta_idx)]
    Assert(int(meta.fields_len) == 5)
    Assert(!meta.reject_unknown)

    // Fields MUST be sorted lexicographically by UTF-8 name with slot_offset 0..4:
    // 0: couponCode (opt), 1: currency (req), 2: customerId (req), 3: items (req), 4: note (opt)
    // => required_mask = (1<<1) | (1<<2) | (1<<3) = 0b01110 = 14
    Assert(meta.required_mask == 0b01110)
    fs := Cast[int](meta.fields_start)
    Assert(plan.plan_fields.Items()[fs + 0].name_utf8 == "couponCode")
    Assert(plan.plan_fields.Items()[fs + 1].name_utf8 == "currency")
    Assert(plan.plan_fields.Items()[fs + 2].name_utf8 == "customerId")
    Assert(plan.plan_fields.Items()[fs + 3].name_utf8 == "items")
    Assert(plan.plan_fields.Items()[fs + 4].name_utf8 == "note")
    for i in 0..5 {
        Assert(int(plan.plan_fields.Items()[fs + i].slot_offset) == i)
    }

    // Verify couponCode Optional -> Str(min_len=3, max_len=12)
    f_coupon := plan.plan_fields.Items()[fs + 0]
    Assert(!f_coupon.required)
    n_coupon_opt := plan.nodes.Items()[Cast[int](f_coupon.plan_idx)]
    Assert(n_coupon_opt.tag == VxPlanTag.Optional)
    n_coupon := plan.nodes.Items()[Cast[int](n_coupon_opt.child_idx)]
    Assert(n_coupon.tag == VxPlanTag.Str)
    Assert(n_coupon.flags == (VxConstraintHasMinLen | VxConstraintHasMaxLen))
    Assert(n_coupon.min_len == 3)
    Assert(n_coupon.max_len == 12)

    // Verify currency sorted EnumStr ["EUR", "GBP", "USD"]
    f_cur := plan.plan_fields.Items()[fs + 1]
    Assert(f_cur.required)
    n_cur := plan.nodes.Items()[Cast[int](f_cur.plan_idx)]
    Assert(n_cur.tag == VxPlanTag.EnumStr)
    Assert(n_cur.str_len == 3)
    Assert(plan.enum_values.Items()[Cast[int](n_cur.str_start) + 0] == "EUR")
    Assert(plan.enum_values.Items()[Cast[int](n_cur.str_start) + 1] == "GBP")
    Assert(plan.enum_values.Items()[Cast[int](n_cur.str_start) + 2] == "USD")

    // Verify customerId Uuid
    n_cid := plan.nodes.Items()[Cast[int](plan.plan_fields.Items()[fs + 2].plan_idx)]
    Assert(n_cid.tag == VxPlanTag.Uuid)

    // Verify items Array(min_len=1, max_len=100) -> Object(qty: IntRange<1,500>, sku: MinLen<2>&MaxLen<32>)
    n_items := plan.nodes.Items()[Cast[int](plan.plan_fields.Items()[fs + 3].plan_idx)]
    Assert(n_items.tag == VxPlanTag.Array)
    Assert(n_items.flags == (VxConstraintHasMinLen | VxConstraintHasMaxLen))
    Assert(n_items.min_len == 1)
    Assert(n_items.max_len == 100)
    n_item_obj := plan.nodes.Items()[Cast[int](n_items.child_idx)]
    Assert(n_item_obj.tag == VxPlanTag.Object)
    im := plan.objects.Items()[Cast[int](n_item_obj.meta_idx)]
    Assert(int(im.fields_len) == 2)
    Assert(im.required_mask == 0b11)
    f_qty := plan.plan_fields.Items()[Cast[int](im.fields_start) + 0]
    f_sku := plan.plan_fields.Items()[Cast[int](im.fields_start) + 1]
    Assert(f_qty.name_utf8 == "qty")
    Assert(f_sku.name_utf8 == "sku")
    n_qty := plan.nodes.Items()[Cast[int](f_qty.plan_idx)]
    Assert(n_qty.tag == VxPlanTag.I64)
    Assert(n_qty.min_i64 == 1)
    Assert(n_qty.max_i64 == 500)
    n_sku := plan.nodes.Items()[Cast[int](f_sku.plan_idx)]
    Assert(n_sku.tag == VxPlanTag.Str)
    Assert(n_sku.min_len == 2)
    Assert(n_sku.max_len == 32)

    // Verify note Optional -> Str(min_len=1, max_len=4, min_bytes=1, max_bytes=8)
    n_note_opt := plan.nodes.Items()[Cast[int](plan.plan_fields.Items()[fs + 4].plan_idx)]
    Assert(n_note_opt.tag == VxPlanTag.Optional)
    n_note := plan.nodes.Items()[Cast[int](n_note_opt.child_idx)]
    Assert(n_note.flags == (VxConstraintHasMinLen | VxConstraintHasMaxLen | VxConstraintHasMinBytes | VxConstraintHasMaxBytes))
    Assert(n_note.min_len == 1)
    Assert(n_note.max_len == 4)
    Assert(n_note.min_bytes == 1)
    Assert(n_note.max_bytes == 8)

    // Verify Strict<CreateOrder> sets reject_unknown == true.
    strict_bytes := LowerTsSchemaToVxsp(a, src, "CreateOrderStrict") else {
        Assert(false)
        return
    }
    strict_plan := TestDecodeVxsp(a, strict_bytes).Must()
    Assert(strict_plan.name == "CreateOrderStrict")
    s_meta := strict_plan.objects.Items()[Cast[int](strict_plan.nodes.Items()[Cast[int](strict_plan.root_idx)].meta_idx)]
    Assert(s_meta.reject_unknown)

    // Verify OrderReceipt
    rcpt_bytes := LowerTsSchemaToVxsp(a, src, "OrderReceipt") else {
        Assert(false)
        return
    }
    rcpt_plan := TestDecodeVxsp(a, rcpt_bytes).Must()
    Assert(rcpt_plan.name == "OrderReceipt")
    rm := rcpt_plan.objects.Items()[Cast[int](rcpt_plan.nodes.Items()[Cast[int](rcpt_plan.root_idx)].meta_idx)]
    Assert(int(rm.fields_len) == 4)
    Assert(rm.required_mask == 0b1111)
    f_created := TestFindField(&rcpt_plan, rm, "createdAt").Must()
    Assert(rcpt_plan.nodes.Items()[Cast[int](f_created.plan_idx)].tag == VxPlanTag.IsoDate)
    f_total := TestFindField(&rcpt_plan, rm, "totalCents").Must()
    Assert(rcpt_plan.nodes.Items()[Cast[int](f_total.plan_idx)].tag == VxPlanTag.I64)
}

test "DiscrimUnion, UserProfile (Email/Url/Tuple/Pattern/FloatRange/Bytes/AnyJson), and UnicodeBounds" (sys: &System) {
    a := sys.arena
    src := """
        type CardPay = { kind: "card"; last4: Pattern<"^[0-9]{4}$">; expMonth: IntRange<1, 12> };
        type AchPay = { kind: "ach"; routing: Pattern<"^[0-9]{9}$">; accountLast4: MinLen<4> & MaxLen<4> };
        type PaymentMethod = CardPay | AchPay;

        interface UserProfile {
            email: Email;
            website: UrlStr | null;
            bornAt: IsoDate;
            handle?: Pattern<"^[a-z][a-z0-9_-]{2,15}$">;
            score: FloatRange<0, 100>;
            coords?: [FloatRange<-90, 90>, FloatRange<-180, 180>];
            active: boolean;
            avatar: Bytes & MinBytes<4> & MaxBytes<1024>;
            meta: unknown;
        }

        interface UnicodeBounds {
            exact1Scalar?: MinLen<1> & MaxLen<1>;
            max2Bytes?: MaxBytes<2>;
            exact4ScalarsMax5Bytes?: MinLen<4> & MaxLen<4> & MaxBytes<5>;
        }
    """

    // 1. PaymentMethod DiscrimUnion
    pm_bytes := LowerTsSchemaToVxsp(a, src, "PaymentMethod") else {
        Assert(false)
        return
    }
    pm := TestDecodeVxsp(a, pm_bytes).Must()
    pm_root := pm.nodes.Items()[Cast[int](pm.root_idx)]
    Assert(pm_root.tag == VxPlanTag.DiscrimUnion)
    Assert(pm_root.pattern == "kind")
    Assert(pm_root.str_len == 2)
    arm0 := pm.union_arms.Items()[Cast[int](pm_root.str_start) + 0]
    arm1 := pm.union_arms.Items()[Cast[int](pm_root.str_start) + 1]
    Assert(arm0.tag_value == "card")
    Assert(arm1.tag_value == "ach")
    card_meta := pm.objects.Items()[Cast[int](pm.nodes.Items()[Cast[int](arm0.plan_idx)].meta_idx)]
    f_last4 := TestFindField(&pm, card_meta, "last4").Must()
    n_last4 := pm.nodes.Items()[Cast[int](f_last4.plan_idx)]
    Assert(n_last4.tag == VxPlanTag.RegexStr)
    Assert(n_last4.pattern == "^[0-9]{4}$")

    // 2. UserProfile
    up_bytes := LowerTsSchemaToVxsp(a, src, "UserProfile") else {
        Assert(false)
        return
    }
    up := TestDecodeVxsp(a, up_bytes).Must()
    up_meta := up.objects.Items()[Cast[int](up.nodes.Items()[Cast[int](up.root_idx)].meta_idx)]
    Assert(int(up_meta.fields_len) == 9)

    f_email := TestFindField(&up, up_meta, "email").Must()
    Assert(up.nodes.Items()[Cast[int](f_email.plan_idx)].tag == VxPlanTag.Email)

    f_web := TestFindField(&up, up_meta, "website").Must()
    n_web := up.nodes.Items()[Cast[int](f_web.plan_idx)]
    Assert(n_web.tag == VxPlanTag.Nullable)
    Assert(up.nodes.Items()[Cast[int](n_web.child_idx)].tag == VxPlanTag.Url)

    f_coords := TestFindField(&up, up_meta, "coords").Must()
    n_copt := up.nodes.Items()[Cast[int](f_coords.plan_idx)]
    Assert(n_copt.tag == VxPlanTag.Optional)
    n_tup := up.nodes.Items()[Cast[int](n_copt.child_idx)]
    Assert(n_tup.tag == VxPlanTag.Tuple)
    tm := up.objects.Items()[Cast[int](n_tup.meta_idx)]
    Assert(int(tm.fields_len) == 2)
    Assert(tm.reject_unknown)
    lat_n := up.nodes.Items()[Cast[int](up.plan_fields.Items()[Cast[int](tm.fields_start) + 0].plan_idx)]
    Assert(lat_n.tag == VxPlanTag.F64)
    Assert(lat_n.min_f64 == -90.0 && lat_n.max_f64 == 90.0)

    f_av := TestFindField(&up, up_meta, "avatar").Must()
    n_av := up.nodes.Items()[Cast[int](f_av.plan_idx)]
    Assert(n_av.tag == VxPlanTag.Bytes)
    Assert(n_av.min_bytes == 4)
    Assert(n_av.max_bytes == 1024)

    f_meta := TestFindField(&up, up_meta, "meta").Must()
    Assert(up.nodes.Items()[Cast[int](f_meta.plan_idx)].tag == VxPlanTag.AnyJson)

    // 3. UnicodeBounds
    ub_bytes := LowerTsSchemaToVxsp(a, src, "UnicodeBounds") else {
        Assert(false)
        return
    }
    ub := TestDecodeVxsp(a, ub_bytes).Must()
    ub_meta := ub.objects.Items()[Cast[int](ub.nodes.Items()[Cast[int](ub.root_idx)].meta_idx)]
    f_ex4 := TestFindField(&ub, ub_meta, "exact4ScalarsMax5Bytes").Must()
    n_ex4 := ub.nodes.Items()[Cast[int](ub.nodes.Items()[Cast[int](f_ex4.plan_idx)].child_idx)]
    Assert(n_ex4.min_len == 4)
    Assert(n_ex4.max_len == 4)
    Assert(n_ex4.max_bytes == 5)
    Assert(n_ex4.flags == (VxConstraintHasMinLen | VxConstraintHasMaxLen | VxConstraintHasMaxBytes))
}

test "Pick, Omit, Partial, Required, Readonly, intersections, extends, merging, and generics" (sys: &System) {
    a := sys.arena
    src := """
        interface Base {
            id: Uuid;
            name: string;
            secret: string;
        }
        interface Timestamped {
            createdAt: IsoDate;
        }
        interface Merged {
            a: string;
        }
        interface Merged {
            b?: number;
        }
        interface Extended extends Base, Timestamped {
            readonly active: boolean;
        }
        type PublicUser = Omit<Base, "secret">;
        type IdOnly = Pick<Base, "id">;
        type PatchUser = Partial<PublicUser>;
        type FullMerged = Required<Merged>;
        type Intersected = Readonly<IdOnly> & { tag: string };
        type Page<T> = { items: ReadonlyArray<T>; total: Int };
        type UserPage = Page<PublicUser>;
        type LangMap = Record<"en" | "fr", string>;
    """

    // Omit
    pub_b := LowerTsSchemaToVxsp(a, src, "PublicUser") else {
        Assert(false)
        return
    }
    pub_p := TestDecodeVxsp(a, pub_b).Must()
    pub_m := pub_p.objects.Items()[Cast[int](pub_p.nodes.Items()[Cast[int](pub_p.root_idx)].meta_idx)]
    Assert(int(pub_m.fields_len) == 2)
    Assert(TestFindField(&pub_p, pub_m, "secret").IsNone())
    Assert(TestFindField(&pub_p, pub_m, "id").IsSome())
    Assert(TestFindField(&pub_p, pub_m, "name").IsSome())

    // Pick
    id_b := LowerTsSchemaToVxsp(a, src, "IdOnly") else {
        Assert(false)
        return
    }
    id_p := TestDecodeVxsp(a, id_b).Must()
    id_m := id_p.objects.Items()[Cast[int](id_p.nodes.Items()[Cast[int](id_p.root_idx)].meta_idx)]
    Assert(int(id_m.fields_len) == 1)
    Assert(TestFindField(&id_p, id_m, "id").IsSome())

    // Partial -> required_mask == 0
    patch_b := LowerTsSchemaToVxsp(a, src, "PatchUser") else {
        Assert(false)
        return
    }
    patch_p := TestDecodeVxsp(a, patch_b).Must()
    patch_m := patch_p.objects.Items()[Cast[int](patch_p.nodes.Items()[Cast[int](patch_p.root_idx)].meta_idx)]
    Assert(int(patch_m.fields_len) == 2)
    Assert(patch_m.required_mask == 0)

    // Required over declaration-merged interface -> both fields required
    fm_b := LowerTsSchemaToVxsp(a, src, "FullMerged") else {
        Assert(false)
        return
    }
    fm_p := TestDecodeVxsp(a, fm_b).Must()
    fm_m := fm_p.objects.Items()[Cast[int](fm_p.nodes.Items()[Cast[int](fm_p.root_idx)].meta_idx)]
    Assert(int(fm_m.fields_len) == 2)
    Assert(fm_m.required_mask == 0b11)

    // Multi-extends interface
    ext_b := LowerTsSchemaToVxsp(a, src, "Extended") else {
        Assert(false)
        return
    }
    ext_p := TestDecodeVxsp(a, ext_b).Must()
    ext_m := ext_p.objects.Items()[Cast[int](ext_p.nodes.Items()[Cast[int](ext_p.root_idx)].meta_idx)]
    Assert(int(ext_m.fields_len) == 5)
    Assert(ext_m.required_mask == 0b11111)

    // Object intersection
    int_b := LowerTsSchemaToVxsp(a, src, "Intersected") else {
        Assert(false)
        return
    }
    int_p := TestDecodeVxsp(a, int_b).Must()
    int_m := int_p.objects.Items()[Cast[int](int_p.nodes.Items()[Cast[int](int_p.root_idx)].meta_idx)]
    Assert(int(int_m.fields_len) == 2)
    Assert(TestFindField(&int_p, int_m, "id").IsSome())
    Assert(TestFindField(&int_p, int_m, "tag").IsSome())

    // Generic alias Page<PublicUser>
    pg_b := LowerTsSchemaToVxsp(a, src, "UserPage") else {
        Assert(false)
        return
    }
    pg_p := TestDecodeVxsp(a, pg_b).Must()
    pg_m := pg_p.objects.Items()[Cast[int](pg_p.nodes.Items()[Cast[int](pg_p.root_idx)].meta_idx)]
    f_pg_items := TestFindField(&pg_p, pg_m, "items").Must()
    n_pg_arr := pg_p.nodes.Items()[Cast[int](f_pg_items.plan_idx)]
    Assert(n_pg_arr.tag == VxPlanTag.Array)
    n_pg_el := pg_p.nodes.Items()[Cast[int](n_pg_arr.child_idx)]
    Assert(n_pg_el.tag == VxPlanTag.Object)
    Assert(int(pg_p.objects.Items()[Cast[int](n_pg_el.meta_idx)].fields_len) == 2)

    // Record<"en" | "fr", string>
    lm_b := LowerTsSchemaToVxsp(a, src, "LangMap") else {
        Assert(false)
        return
    }
    lm_p := TestDecodeVxsp(a, lm_b).Must()
    lm_m := lm_p.objects.Items()[Cast[int](lm_p.nodes.Items()[Cast[int](lm_p.root_idx)].meta_idx)]
    Assert(int(lm_m.fields_len) == 2)
    Assert(TestFindField(&lm_p, lm_m, "en").IsSome())
    Assert(TestFindField(&lm_p, lm_m, "fr").IsSome())
}

test "Prism AST lowering for schema<T>() and route.*<Req, Res> with forward refs vs default erasure" (sys: &System) {
    a := sys.arena
    src := """
        const s = schema<LaterReq>();
        const r1 = route.post<LaterReq, LaterRes>("/orders", { status: 201 }, (req) => req);
        const r2 = route.get<LaterRes>("/orders/:id", () => ({ ok: true }));
        const nested = schema<Array<Array<string>>>();

        interface LaterReq {
            id: Uuid;
        }
        interface LaterRes {
            ok: boolean;
        }
    """

    // 1. Default (`velox_schema_lowering == false`) MUST erase type args cleanly with zero `__vxsp_b64` literals!
    u_off := TestParseVxUnit(a, src, false) else {
        Assert(false)
        return
    }
    Assert(u_off.canonical_error.IsNone())
    var saw_vxsp_off := false
    for sl in u_off.lits.strings {
        if (str.From(sl.cooked) else { "" }) == "__vxsp_b64" {
            saw_vxsp_off = true
        }
    }
    Assert(!saw_vxsp_off)

    // 2. Enabled (`velox_schema_lowering == true`) lowers forward-ref `LaterReq` / `LaterRes` and nested `>>>`!
    u_on := TestParseVxUnit(a, src, true) else {
        Assert(false)
        return
    }
    Assert(u_on.canonical_error.IsNone())
    expected_req_b64 := LowerTsSchemaToVxspBase64(a, src, "LaterReq") else {
        Assert(false)
        return
    }
    expected_res_b64 := LowerTsSchemaToVxspBase64(a, src, "LaterRes") else {
        Assert(false)
        return
    }
    var found_req_b64 := 0
    var found_res_b64 := 0
    var found_req_key := false
    var found_res_key := false
    for sl in u_on.lits.strings {
        sv := str.From(sl.cooked) else { "" }
        if sv == expected_req_b64 { found_req_b64 += 1 }
        if sv == expected_res_b64 { found_res_b64 += 1 }
        if sv == "__req_vxsp_b64" { found_req_key = true }
        if sv == "__res_vxsp_b64" { found_res_key = true }
    }
    // `LaterReq` lowered twice (schema<LaterReq>() + route.post<LaterReq, LaterRes>), `LaterRes` twice (route.post + route.get).
    Assert(found_req_b64 == 2)
    Assert(found_res_b64 == 2)
    Assert(found_req_key)
    Assert(found_res_key)
}

test "unsupported and invalid TypeScript types fail loudly with compile-time diagnostics" (sys: &System) {
    a := sys.arena

    // 1. Conditional type
    Assert(TestLowerMustFail(a, "type Cond<T> = T extends string ? number : boolean;", "Cond<string>"))
    // 2. Mapped type
    Assert(TestLowerMustFail(a, "type Mapped = { [K in \"a\" | \"b\"]: string };", "Mapped"))
    // 3. keyof operator
    Assert(TestLowerMustFail(a, "interface A { x: string } type K = keyof A;", "K"))
    // 4. typeof type query
    Assert(TestLowerMustFail(a, "const v = 1; type T = typeof v;", "T"))
    // 5. Indexed access T["x"]
    Assert(TestLowerMustFail(a, "interface A { x: string } type X = A[\"x\"];", "X"))
    // 6. Unresolved cross-file type
    Assert(TestLowerMustFail(a, "import type { ExternalOrder } from \"./other\";", "ExternalOrder"))
    // 7. Cyclic type reference
    Assert(TestLowerMustFail(a, "interface Node { next: Node }", "Node"))
    // 8. Non-discriminated unions (primitive union + un-discriminated object union + duplicate discriminator tags)
    Assert(TestLowerMustFail(a, "", "string | number"))
    Assert(TestLowerMustFail(a, "", "{ a: string } | { b: number }"))
    Assert(TestLowerMustFail(a, "", "{ kind: \"x\"; a: string } | { kind: \"x\"; b: number }"))
    // 9. Unsatisfiable bounds
    Assert(TestLowerMustFail(a, "", "MinLen<10> & MaxLen<5>"))
    Assert(TestLowerMustFail(a, "", "IntRange<10, 1>"))

    // 10. ParseSource with velox_schema_lowering=true surfaces ParseErrorKind on conditional / unresolved / bad union!
    Assert(TestParseVxErrorKind(a, "const s = schema<string extends number ? boolean : string>();").Must() == ParseErrorKind.VeloxSchemaUnsupportedType)
    Assert(TestParseVxErrorKind(a, "const s = schema<MissingCrossFileType>();").Must() == ParseErrorKind.VeloxSchemaUnresolvedType)
    Assert(TestParseVxErrorKind(a, "const s = schema<string | number>();").Must() == ParseErrorKind.VeloxSchemaInvalidUnion)
}

test "[B-1/B-3]: bounded postfix array depth and comparison operator 'schema < x >= 0' preservation" (sys: &System) {
    a := sys.arena

    // B-1: 200 postfix `[]` pairs MUST fail cleanly with depth limit (never stack-overflowing `VxEmitNode`).
    var deep_buf := List[u8].New(a)
    _ = deep_buf.Extend("string".AsBytes()) else {
        Assert(false)
        return
    }
    for _ in 0..200 {
        _ = deep_buf.Extend("[]".AsBytes()) else {
            Assert(false)
            return
        }
    }
    deep_expr := str.From(deep_buf.Items()) else {
        Assert(false)
        return
    }
    Assert(TestLowerMustFail(a, "", deep_expr))

    // B-3: `schema < x >= 0` must parse as two BinaryExprs (NO AssignmentExpr!) under velox_schema_lowering=true,
    // while nested `schema<Array<Array<string>>>()` still lowers cleanly.
    cmp_src := "let schema = 5, x = 10; const r = schema < x >= 0;"
    u_cmp := TestParseVxUnit(a, cmp_src, true) else {
        Assert(false)
        return
    }
    Assert(u_cmp.canonical_error.IsNone())
    var saw_assign := false
    for n in u_cmp.bodies[0].nodes {
        if n.kind == NodeKind.AssignExpr {
            saw_assign = true
        }
    }
    Assert(!saw_assign)

    nested_src := "const n = schema<Array<Array<string>>>();"
    u_nested := TestParseVxUnit(a, nested_src, true) else {
        Assert(false)
        return
    }
    Assert(u_nested.canonical_error.IsNone())
}

test "[B-2]: exponential Billion-Laughs alias DAG fails fast with step/node budget error" (sys: &System) {
    a := sys.arena
    dag_src := """
        type T0 = [string, string, string, string, string, string, string, string, string, string];
        type T1 = [T0, T0, T0, T0, T0, T0, T0, T0, T0, T0];
        type T2 = [T1, T1, T1, T1, T1, T1, T1, T1, T1, T1];
        type T3 = [T2, T2, T2, T2, T2, T2, T2, T2, T2, T2];
        type T4 = [T3, T3, T3, T3, T3, T3, T3, T3, T3, T3];
        type T5 = [T4, T4, T4, T4, T4, T4, T4, T4, T4, T4];
        type T6 = [T5, T5, T5, T5, T5, T5, T5, T5, T5, T5];
        type T7 = [T6, T6, T6, T6, T6, T6, T6, T6, T6, T6];
    """
    Assert(TestLowerMustFail(a, dag_src, "T7"))
}

test "user-defined types shadow built-in Velox constraints while velox/types imports keep refinements" (sys: &System) {
    a := sys.arena
    // 1. User-defined `type Int = string` and `interface Email { addr: string }` must NOT be shadowed.
    shadow_src := """
        type Int = string;
        interface Email {
            addr: string;
        }
        export interface Payload {
            count: Int;
            contact: Email;
        }
    """
    bytes := LowerTsSchemaToVxsp(a, shadow_src, "Payload") else {
        Assert(false)
        return
    }
    plan := TestDecodeVxsp(a, bytes).Must()
    root := plan.nodes.Items()[Cast[int](plan.root_idx)]
    Assert(root.tag == VxPlanTag.Object)
    meta := plan.objects.Items()[Cast[int](root.meta_idx)]
    fs := Cast[int](meta.fields_start)
    // Sorted fields: 0=contact (Object), 1=count (Str — NOT I64!).
    f_contact := plan.plan_fields.Items()[fs + 0]
    f_count := plan.plan_fields.Items()[fs + 1]
    Assert(f_contact.name_utf8 == "contact" && plan.nodes.Items()[Cast[int](f_contact.plan_idx)].tag == VxPlanTag.Object)
    Assert(f_count.name_utf8 == "count" && plan.nodes.Items()[Cast[int](f_count.plan_idx)].tag == VxPlanTag.Str)

    // 2. Explicit `import type { Int, Email } from "velox/types"` still lowers to I64 and Email.
    vx_src := """
        import type { Int, Email } from "velox/types";
        export interface VxPayload {
            count: Int;
            contact: Email;
        }
    """
    vx_bytes := LowerTsSchemaToVxsp(a, vx_src, "VxPayload") else {
        Assert(false)
        return
    }
    vx_plan := TestDecodeVxsp(a, vx_bytes).Must()
    vx_root := vx_plan.nodes.Items()[Cast[int](vx_plan.root_idx)]
    vx_meta := vx_plan.objects.Items()[Cast[int](vx_root.meta_idx)]
    vfs := Cast[int](vx_meta.fields_start)
    Assert(vx_plan.nodes.Items()[Cast[int](vx_plan.plan_fields.Items()[vfs + 0].plan_idx)].tag == VxPlanTag.Email)
    Assert(vx_plan.nodes.Items()[Cast[int](vx_plan.plan_fields.Items()[vfs + 1].plan_idx)].tag == VxPlanTag.I64)
}
