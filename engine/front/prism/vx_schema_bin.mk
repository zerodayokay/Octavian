// Velox Phase-A ShapePlan `"VXSP"` v1 binary encoder, Base64 framing, and structural type IR.
// Byte-for-byte wire-compatible with Velox `core/vx_base/shape_plan.mk` (`DecodeShapePlan`). Zero `unsafe`.

const VxspMagicByteV: u8 = 0x56
const VxspMagicByteX: u8 = 0x58
const VxspMagicByteS: u8 = 0x53
const VxspMagicByteP: u8 = 0x50
const VxspFormatVersion: u16 = 1
const VxspReservedHeader: u16 = 0

const VxWireByteMaskU16: u16 = 0xFF
const VxWireByteMaskU32: u32 = 0xFF
const VxWireShiftByte1U16: u16 = 8
const VxWireShiftByte1U32: u32 = 8
const VxWireShiftByte2U32: u32 = 16
const VxWireShiftByte3U32: u32 = 24
const VxWireLowU32MaskU64: u64 = 0xFFFF_FFFF
const VxWireShiftHiU32U64: u64 = 32

const VxBase64Alphabet: str = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
const VxBase64PadByte: u8 = 0x3D
const VxBase64GroupBytes: int = 3
const VxBase64Shift0: u32 = 2
const VxBase64Shift1Hi: u32 = 4
const VxBase64Shift1Lo: u32 = 4
const VxBase64Shift2Hi: u32 = 2
const VxBase64Shift2Lo: u32 = 6
const VxBase64Mask6: u32 = 0x3F
const VxBase64MaskLo2: u32 = 0x03
const VxBase64MaskLo4: u32 = 0x0F

const VxPlanTagCodeNull: u8 = 0
const VxPlanTagCodeBool: u8 = 1
const VxPlanTagCodeI64: u8 = 2
const VxPlanTagCodeF64: u8 = 3
const VxPlanTagCodeStr: u8 = 4
const VxPlanTagCodeBytes: u8 = 5
const VxPlanTagCodeUuid: u8 = 6
const VxPlanTagCodeEmail: u8 = 7
const VxPlanTagCodeIsoDate: u8 = 8
const VxPlanTagCodeUrl: u8 = 9
const VxPlanTagCodeRegexStr: u8 = 10
const VxPlanTagCodeEnumStr: u8 = 11
const VxPlanTagCodeArray: u8 = 12
const VxPlanTagCodeTuple: u8 = 13
const VxPlanTagCodeObject: u8 = 14
const VxPlanTagCodeDiscrimUnion: u8 = 15
const VxPlanTagCodeNullable: u8 = 16
const VxPlanTagCodeOptional: u8 = 17
const VxPlanTagCodeAnyJson: u8 = 18

const VxConstraintHasMinI64: u32 = 1 << 0
const VxConstraintHasMaxI64: u32 = 1 << 1
const VxConstraintHasMinF64: u32 = 1 << 2
const VxConstraintHasMaxF64: u32 = 1 << 3
const VxConstraintHasMinLen: u32 = 1 << 4
const VxConstraintHasMaxLen: u32 = 1 << 5
const VxConstraintHasMinBytes: u32 = 1 << 6
const VxConstraintHasMaxBytes: u32 = 1 << 7

const VxRequiredMaskMaxFields: int = 64
const VxMaxTypeEvalDepth: int = 64
const VxMaxSchemaNodes: int = 4096
const VxMaxTypeEvalSteps: int = 16384
const VxMaxValStoreNodes: int = VxMaxSchemaNodes * 4
const VxMaxReExportHops: int = 32
const VxMaxCrossFileModules: int = 256
const VxNoValIdx: u32 = 0xFFFF_FFFF
const VxNoStrIdx: u32 = 0xFFFF_FFFF

/// Compile-time diagnostic error returned by `LowerTsSchemaToVxsp` / `LowerTsSchemaToVxspBase64`.
export error VxspLowerError(pos: u32, reason: str)

/// Combined error union returned by direct TypeScript-to-VXSP lowering entry points.
export type VxspError = OutOfMemory | SourceTooLarge | LexError | ParseError | VxspLowerError

// PlanTag enum matching Velox `core/vx_base/shape_plan.mk` opcodes 0..18.
enum VxPlanTag: u8 {
    Null
    Bool
    I64
    F64
    Str
    Bytes
    Uuid
    Email
    IsoDate
    Url
    RegexStr
    EnumStr
    Array
    Tuple
    Object
    DiscrimUnion
    Nullable
    Optional
    AnyJson
}

VxPlanTagToU8(t: VxPlanTag): u8 {
    return match t {
        .Null { VxPlanTagCodeNull }
        .Bool { VxPlanTagCodeBool }
        .I64 { VxPlanTagCodeI64 }
        .F64 { VxPlanTagCodeF64 }
        .Str { VxPlanTagCodeStr }
        .Bytes { VxPlanTagCodeBytes }
        .Uuid { VxPlanTagCodeUuid }
        .Email { VxPlanTagCodeEmail }
        .IsoDate { VxPlanTagCodeIsoDate }
        .Url { VxPlanTagCodeUrl }
        .RegexStr { VxPlanTagCodeRegexStr }
        .EnumStr { VxPlanTagCodeEnumStr }
        .Array { VxPlanTagCodeArray }
        .Tuple { VxPlanTagCodeTuple }
        .Object { VxPlanTagCodeObject }
        .DiscrimUnion { VxPlanTagCodeDiscrimUnion }
        .Nullable { VxPlanTagCodeNullable }
        .Optional { VxPlanTagCodeOptional }
        .AnyJson { VxPlanTagCodeAnyJson }
    }
}

struct VxPlanField {
    name_utf8: str
    atom_id: u32
    plan_idx: u32
    slot_offset: u16
    required: bool
}

struct VxPlanObjectMeta {
    fields_start: u32
    fields_len: u16
    required_mask: u64
    reject_unknown: bool
    oct_shape_id: u32
}

struct VxPlanUnionArm {
    tag_value: str
    plan_idx: u32
}

struct VxPlanNode {
    tag: VxPlanTag
    flags: u32
    min_i64: i64
    max_i64: i64
    min_f64: f64
    max_f64: f64
    min_len: u32
    max_len: u32
    min_bytes: u32
    max_bytes: u32
    child_idx: u32
    meta_idx: u32
    str_start: u32
    str_len: u32
    pattern: str
}

VxPlanNode.Simple(tag: VxPlanTag): VxPlanNode {
    return VxPlanNode(
        tag: tag,
        flags: 0,
        min_i64: 0,
        max_i64: 0,
        min_f64: 0.0,
        max_f64: 0.0,
        min_len: 0,
        max_len: 0,
        min_bytes: 0,
        max_bytes: 0,
        child_idx: 0,
        meta_idx: 0,
        str_start: 0,
        str_len: 0,
        pattern: "",
    )
}

view struct VxShapePlan {
    name: str
    root_idx: u32
    nodes: List[VxPlanNode]
    plan_fields: List[VxPlanField]
    objects: List[VxPlanObjectMeta]
    enum_values: List[str]
    union_arms: List[VxPlanUnionArm]
}

VxShapePlan.New(a: &Arena, name: str): VxShapePlan from a, name {
    return VxShapePlan(
        name: name,
        root_idx: 0,
        nodes: List[VxPlanNode].New(a),
        plan_fields: List[VxPlanField].New(a),
        objects: List[VxPlanObjectMeta].New(a),
        enum_values: List[str].New(a),
        union_arms: List[VxPlanUnionArm].New(a),
    )
}

VxPutU16(out: mut List[u8], v: u16): OutOfMemory!void {
    try out.Push(Trunc[u8](v & VxWireByteMaskU16))
    try out.Push(Trunc[u8]((v >> VxWireShiftByte1U16) & VxWireByteMaskU16))
}

VxPutU32(out: mut List[u8], v: u32): OutOfMemory!void {
    try out.Push(Trunc[u8](v & VxWireByteMaskU32))
    try out.Push(Trunc[u8]((v >> VxWireShiftByte1U32) & VxWireByteMaskU32))
    try out.Push(Trunc[u8]((v >> VxWireShiftByte2U32) & VxWireByteMaskU32))
    try out.Push(Trunc[u8]((v >> VxWireShiftByte3U32) & VxWireByteMaskU32))
}

VxPutU64(out: mut List[u8], v: u64): OutOfMemory!void {
    try VxPutU32(mut *out, Trunc[u32](v & VxWireLowU32MaskU64))
    try VxPutU32(mut *out, Trunc[u32]((v >> VxWireShiftHiU32U64) & VxWireLowU32MaskU64))
}

VxPutLenStr(out: mut List[u8], s: str): OutOfMemory!void {
    bs := s.AsBytes()
    try VxPutU32(mut *out, Trunc[u32](Cast[u64](bs.Len())))
    for b in bs {
        try out.Push(b)
    }
}

// Encodes `VxShapePlan` into deterministic `"VXSP"` v1 little-endian binary bytes
// matching Velox `core/vx_base/shape_plan.mk` (`ShapePlan.Encode` / `DecodeShapePlan`).
VxShapePlan.Encode(&self, out: mut List[u8]): OutOfMemory!void {
    try out.Push(VxspMagicByteV)
    try out.Push(VxspMagicByteX)
    try out.Push(VxspMagicByteS)
    try out.Push(VxspMagicByteP)
    try VxPutU16(mut *out, VxspFormatVersion)
    try VxPutU16(mut *out, VxspReservedHeader)
    try VxPutLenStr(mut *out, self.name)
    try VxPutU32(mut *out, self.root_idx)
    try VxPutU32(mut *out, Trunc[u32](Cast[u64](self.nodes.Len())))
    try VxPutU32(mut *out, Trunc[u32](Cast[u64](self.plan_fields.Len())))
    try VxPutU32(mut *out, Trunc[u32](Cast[u64](self.objects.Len())))
    try VxPutU32(mut *out, Trunc[u32](Cast[u64](self.enum_values.Len())))
    try VxPutU32(mut *out, Trunc[u32](Cast[u64](self.union_arms.Len())))

    for n in self.nodes.Items() {
        try out.Push(VxPlanTagToU8(n.tag))
        try VxPutU32(mut *out, n.flags)
        try VxPutU64(mut *out, Trunc[u64](n.min_i64))
        try VxPutU64(mut *out, Trunc[u64](n.max_i64))
        try VxPutU64(mut *out, n.min_f64.Bits())
        try VxPutU64(mut *out, n.max_f64.Bits())
        try VxPutU32(mut *out, n.min_len)
        try VxPutU32(mut *out, n.max_len)
        try VxPutU32(mut *out, n.min_bytes)
        try VxPutU32(mut *out, n.max_bytes)
        try VxPutU32(mut *out, n.child_idx)
        try VxPutU32(mut *out, n.meta_idx)
        try VxPutU32(mut *out, n.str_start)
        try VxPutU32(mut *out, n.str_len)
        try VxPutLenStr(mut *out, n.pattern)
    }
    for f in self.plan_fields.Items() {
        try VxPutLenStr(mut *out, f.name_utf8)
        try VxPutU32(mut *out, f.atom_id)
        try VxPutU32(mut *out, f.plan_idx)
        try VxPutU16(mut *out, f.slot_offset)
        try out.Push(if f.required { 1 } else { 0 })
    }
    for o in self.objects.Items() {
        try VxPutU32(mut *out, o.fields_start)
        try VxPutU16(mut *out, o.fields_len)
        try out.Push(if o.reject_unknown { 1 } else { 0 })
        try VxPutU64(mut *out, o.required_mask)
        try VxPutU32(mut *out, o.oct_shape_id)
    }
    for ev in self.enum_values.Items() {
        try VxPutLenStr(mut *out, ev)
    }
    for arm in self.union_arms.Items() {
        try VxPutLenStr(mut *out, arm.tag_value)
        try VxPutU32(mut *out, arm.plan_idx)
    }
}

// Standard RFC 4648 Base64 encoder for embedding `"VXSP"` v1 payloads in lowered JS AST literals.
VxEncodeBase64(a: &Arena, data: []u8): OutOfMemory!str from a {
    alpha := VxBase64Alphabet.AsBytes()
    n := data.Len()
    out_len := ((n + VxBase64GroupBytes - 1) / VxBase64GroupBytes) * 4
    var out := try a.Slice[u8](out_len)
    var di := 0
    var oi := 0
    for di + VxBase64GroupBytes <= n {
        b0 := u32(data[di])
        b1 := u32(data[di + 1])
        b2 := u32(data[di + 2])
        out[oi] = alpha[Cast[int]((b0 >> VxBase64Shift0) & VxBase64Mask6)]
        out[oi + 1] = alpha[Cast[int](((b0 & VxBase64MaskLo2) << VxBase64Shift1Hi) | ((b1 >> VxBase64Shift1Lo) & VxBase64MaskLo4))]
        out[oi + 2] = alpha[Cast[int](((b1 & VxBase64MaskLo4) << VxBase64Shift2Hi) | ((b2 >> VxBase64Shift2Lo) & VxBase64MaskLo2))]
        out[oi + 3] = alpha[Cast[int](b2 & VxBase64Mask6)]
        di += VxBase64GroupBytes
        oi += 4
    }
    rem := n - di
    if rem == 1 {
        b0 := u32(data[di])
        out[oi] = alpha[Cast[int]((b0 >> VxBase64Shift0) & VxBase64Mask6)]
        out[oi + 1] = alpha[Cast[int]((b0 & VxBase64MaskLo2) << VxBase64Shift1Hi)]
        out[oi + 2] = VxBase64PadByte
        out[oi + 3] = VxBase64PadByte
    } else if rem == 2 {
        b0 := u32(data[di])
        b1 := u32(data[di + 1])
        out[oi] = alpha[Cast[int]((b0 >> VxBase64Shift0) & VxBase64Mask6)]
        out[oi + 1] = alpha[Cast[int](((b0 & VxBase64MaskLo2) << VxBase64Shift1Hi) | ((b1 >> VxBase64Shift1Lo) & VxBase64MaskLo4))]
        out[oi + 2] = alpha[Cast[int]((b1 & VxBase64MaskLo4) << VxBase64Shift2Hi)]
        out[oi + 3] = VxBase64PadByte
    }
    return str.From(out[..]) else { "" }
}

// Same-file `interface` or `type` declaration byte span captured during parsing when `velox_schema_lowering == true`.
struct VxTypeDeclSpan {
    name: str
    is_interface: bool
    is_exported: bool
    decl_start: u32
    decl_end: u32
}

/// TypeScript import binding captured for cross-file Velox schema lowering.
export struct VxTypeImport {
    /// Local binding name inside the importing module.
    export local_name: str
    /// Imported export name (`"default"` for default imports; `""` for namespace `* as Ns` imports).
    export imported_name: str
    /// Raw module specifier string from the `from "..."` clause.
    export specifier: str
    /// True for namespace imports (`import type * as Ns from "..."` or `import * as Ns from "..."`).
    export is_namespace: bool
    /// Source byte offset inside the importing unit (`0` inside serialized `"VXTS"` summaries).
    export pos: u32
}

/// TypeScript type export or re-export entry captured for cross-file Velox schema lowering.
export struct VxTypeReExport {
    /// Exported symbol name (`""` for bare `export [type] * from "..."`).
    export exported_name: str
    /// Local declaration/import name (when `specifier == none`) or remote export name (when `specifier != none`).
    export target_name: str
    /// Target module specifier when re-exporting with `from "..."`, or `none` for local `export type { ... }`.
    export specifier: ?str
    /// True for star re-exports (`export [type] * [as Ns] from "..."`).
    export is_star: bool
    /// Source byte offset inside the exporting unit (`0` inside serialized `"VXTS"` summaries).
    export pos: u32
}

// Active `(scope_idx, decl_name)` cycle guard entry inside `VxEvaluator.resolving`.
struct VxResolvingKey {
    scope_idx: int
    name_id: u32
}

// Deferred schema lowering entry patched into `LiteralTable` once all same-file declarations are collected.
struct VxPendingSchema {
    lit_idx: u32
    name_lit_idx: u32
    has_name_lit: bool
    type_start: u32
    type_end: u32
    pos: u32
}

// Target intrinsic call recognized for Phase-A schema lowering.
enum VxCallTargetKind: u8 {
    None
    Schema
    RouteResOnly
    RouteReqOnly
    RouteReqRes
}

// Byte spans captured for 1 or 2 type arguments on a `schema<T>()` or `route.*<Req, Res>(...)` call.
struct VxCapturedTypeArgs {
    kind: VxCallTargetKind
    count: u32
    t0_start: u32
    t0_end: u32
    t1_start: u32
    t1_end: u32
    pos: u32
}

const EmptyVxCapturedTypeArgs: VxCapturedTypeArgs = VxCapturedTypeArgs(
    kind: VxCallTargetKind.None,
    count: 0,
    t0_start: 0,
    t0_end: 0,
    t1_start: 0,
    t1_end: 0,
    pos: 0,
)

// Structural type evaluation values (flat arena-backed store using u32 indices).
enum VxValKind: u8 {
    Primitive
    StrLit
    NumLit
    EnumStr
    Array
    Tuple
    Object
    DiscrimUnion
    Nullable
    Optional
    Undefined
    BrandMarker
}

struct VxValField {
    name_id: u32
    val_idx: u32
    optional: bool
}

struct VxValArm {
    tag_id: u32
    obj_val_idx: u32
}

struct VxVal {
    kind: VxValKind
    tag: VxPlanTag
    flags: u32
    min_i64: i64
    max_i64: i64
    min_f64: f64
    max_f64: f64
    min_len: u32
    max_len: u32
    min_bytes: u32
    max_bytes: u32
    num_val: f64
    str_id: u32
    child_idx: u32
    list_start: u32
    list_len: u32
    reject_unknown: bool
    is_len_refinement: bool
    is_bytes_refinement: bool
}

VxVal.OfKind(kind: VxValKind): VxVal {
    return VxVal(
        kind: kind,
        tag: VxPlanTag.Null,
        flags: 0,
        min_i64: 0,
        max_i64: 0,
        min_f64: 0.0,
        max_f64: 0.0,
        min_len: 0,
        max_len: 0,
        min_bytes: 0,
        max_bytes: 0,
        num_val: 0.0,
        str_id: VxNoStrIdx,
        child_idx: 0,
        list_start: 0,
        list_len: 0,
        reject_unknown: false,
        is_len_refinement: false,
        is_bytes_refinement: false,
    )
}

VxVal.Prim(tag: VxPlanTag): VxVal {
    var v := VxVal.OfKind(VxValKind.Primitive)
    v.tag = tag
    return v
}

struct VxTypeBinding {
    name_id: u32
    val_idx: u32
}

view struct VxValStore {
    str_pool: List[str]
    vals: List[VxVal]
    val_fields: List[VxValField]
    elems: List[u32]
    strs: List[u32]
    arms: List[VxValArm]
}

VxValStore.New(a: &Arena): VxValStore from a {
    return VxValStore(
        str_pool: List[str].New(a),
        vals: List[VxVal].New(a),
        val_fields: List[VxValField].New(a),
        elems: List[u32].New(a),
        strs: List[u32].New(a),
        arms: List[VxValArm].New(a),
    )
}

VxValStore.InternStr(mut self, a: &Arena into self, s: str): OutOfMemory!u32 {
    items := self.str_pool.Items()
    for i in 0..items.Len() {
        if items[i] == s {
            return Trunc[u32](Cast[u64](i))
        }
    }
    owned := try a.Dup(s)
    idx := Trunc[u32](Cast[u64](self.str_pool.Len()))
    try self.str_pool.Push(owned)
    return idx
}

VxValStore.Str(&self, id: u32): str from self.str_pool {
    if id == VxNoStrIdx {
        return ""
    }
    return self.str_pool.Items()[Cast[int](id)]
}

VxValStore.CompareIds(&self, a: u32, b: u32): int {
    return VxCompareUtf8(self.Str(a), self.Str(b))
}

VxValStore.Add(mut self, v: VxVal): VxspError!u32 {
    if self.vals.Len() >= VxMaxValStoreNodes {
        fail VxspLowerError(pos: 0, reason: "schema type expansion exceeded maximum value store node budget")
    }
    idx := Trunc[u32](Cast[u64](self.vals.Len()))
    try self.vals.Push(v)
    return idx
}

VxValStore.Get(&self, idx: u32): VxVal {
    return self.vals.Items()[Cast[int](idx)]
}

VxCompareUtf8(a: str, b: str): int {
    ba := a.AsBytes()
    bb := b.AsBytes()
    n := if ba.Len() < bb.Len() { ba.Len() } else { bb.Len() }
    for i in 0..n {
        if ba[i] < bb[i] {
            return -1
        }
        if ba[i] > bb[i] {
            return 1
        }
    }
    if ba.Len() < bb.Len() {
        return -1
    }
    if ba.Len() > bb.Len() {
        return 1
    }
    return 0
}
