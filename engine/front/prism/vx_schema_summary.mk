import std.hash
import std.simd

// Portable `"VXTS"` v1 TypeScript `TypeSummary` binary codec, transitive helper collector,
// and offline `VxTypeSummaryIndex` / `VxTypeResolver`.
// Zero `unsafe`, 100% G1 panic-free on arbitrary untrusted binary payloads.

const VxtsMagicByteV: u8 = 0x56
const VxtsMagicByteX: u8 = 0x58
const VxtsMagicByteT: u8 = 0x54
const VxtsMagicByteS: u8 = 0x53
const VxtsFormatVersion: u16 = 1
const VxtsReservedHeader: u16 = 0
const VxtsMinPayloadBytes: int = 20

const VxtsDeclFlagInterface: u8 = 1 << 0
const VxtsDeclFlagExported: u8 = 1 << 1
const VxtsDeclFlagValidMask: u8 = VxtsDeclFlagInterface | VxtsDeclFlagExported

const VxtsImportFlagNamespace: u8 = 1 << 0
const VxtsImportFlagValidMask: u8 = VxtsImportFlagNamespace

const VxtsReExportFlagHasSpec: u8 = 1 << 0
const VxtsReExportFlagStar: u8 = 1 << 1
const VxtsReExportFlagValidMask: u8 = VxtsReExportFlagHasSpec | VxtsReExportFlagStar

const VxtsMinDeclBytes: int = 9
const VxtsMinImportBytes: int = 13
const VxtsMinReExportBytes: int = 9

/// Maximum permitted byte length of a single `"VXTS"` v1 TypeSummary payload (2 MiB DoS cap).
export const VxtsMaxBytes: int = 2 * 1024 * 1024
const VxtsMaxDecls: int = 2048
const VxtsMaxImports: int = 2048
const VxtsMaxReExports: int = 2048
const VxtsMaxStringBytes: int = 256 * 1024

const VxPathSlash: u8 = 0x2F
const VxPathBackslash: u8 = 0x5C
const VxPathDot: u8 = 0x2E
const VxFingerDomainTag: str = "VXTS-IDX-v1"
const VxExtJs: str = ".js"
const VxExtMjs: str = ".mjs"
const VxExtJsx: str = ".jsx"

/// Failure kind returned when decoding or registering an `"VXTS"` v1 TypeSummary (`G1` panic-free).
export enum VxtsErrorKind {
    /// Payload is truncated or shorter than required framing/string bounds.
    Truncated
    /// Magic bytes are not `"VXTS"`.
    BadMagic
    /// Format version or reserved header word is unsupported.
    BadVersion
    /// Payload exceeds DoS caps (`VxtsMaxBytes`, record count caps, or string caps).
    TooLarge
    /// Invalid flags, empty required identifier/specifier, non-UTF-8 bytes, or trailing garbage.
    CorruptPayload
    /// Arena memory exhausted.
    OutOfMemory
}

/// Error returned by `"VXTS"` decoding and `VxTypeSummaryIndex.AddVxts`.
export error VxtsError(kind: VxtsErrorKind)

/// One declaration stored inside an `VxTypeSummary` (either an exported type or a transitively needed local helper).
export struct VxSummaryDecl {
    /// Declared identifier name.
    export name: str
    /// True for `interface`, false for `type` alias.
    export is_interface: bool
    /// True iff directly exported (`export interface` / `export type`); false for private helpers.
    export is_exported: bool
    /// Canonical TypeScript declaration text starting at the declaration name (preserving `<T, ...>`).
    export body: str
    /// Byte offset inside the root source unit (`0` for decoded remote `"VXTS"` summaries).
    export base_off: u32
}

/// Decoded portable TypeScript module type summary (`"VXTS"` v1).
export struct VxTypeSummary {
    /// Exported declarations plus local helpers transitively referenced by exported declarations.
    export decls: []VxSummaryDecl
    /// Import bindings referenced by exported/helper declarations or local re-exports.
    export imports: []VxTypeImport
    /// Type exports and re-exports (`export type { ... }`, `export type * from "..."`, etc.).
    export reexports: []VxTypeReExport
}

const VxEmptyBytesArr: [0]u8 = []
const VxEmptyDeclsArr: [0]VxSummaryDecl = []
const VxEmptyImportsArr: [0]VxTypeImport = []
const VxEmptyReExportsArr: [0]VxTypeReExport = []

/// Returns an empty `VxTypeSummary` containing zero declarations, imports, and re-exports.
export VxTypeSummary.Empty(): VxTypeSummary {
    return VxTypeSummary(decls: &VxEmptyDeclsArr, imports: &VxEmptyImportsArr, reexports: &VxEmptyReExportsArr)
}

/// Cross-file TypeScript type summary resolver interface for Velox `schema<T>()` / `route.*<Req, Res>` lowering.
export interface VxTypeResolver {
    /// Resolves import `specifier` relative to canonical `referrer_id`, returning the canonical target module ID or `none`.
    ResolveModuleId(mut self, a: &Arena, referrer_id: str, specifier: str): OutOfMemory!?str from a
    /// Loads (and optionally caches) the `VxTypeSummary` for canonical `module_id`, or `none` if unavailable.
    LoadTypeSummary(mut self, a: &Arena, module_id: str): OutOfMemory!?VxTypeSummary from a
}

// Active lexical module scope evaluated by `VxEvaluator` (root source unit or imported `VxTypeSummary`).
struct VxModuleScope {
    module_id: str
    decls: []VxSummaryDecl
    imports: []VxTypeImport
    reexports: []VxTypeReExport
}

// Zero-cost resolver used when no cross-file index or live host loader is active.
struct VxNoTypeResolver {
    unused: u8
}

impl VxTypeResolver for VxNoTypeResolver {
    ResolveModuleId(mut self, a: &Arena, referrer_id: str, specifier: str): OutOfMemory!?str from a {
        _ = a
        _ = referrer_id
        _ = specifier
        return none
    }

    LoadTypeSummary(mut self, a: &Arena, module_id: str): OutOfMemory!?VxTypeSummary from a {
        _ = a
        _ = module_id
        return none
    }
}

// Cursor over an untrusted `"VXTS"` byte slice (zero allocations, 100% bounds-checked).
struct VxtsReader {
    data: []u8
    pos: int
}

VxtsReader.U8(mut self): VxtsError!u8 {
    if self.pos >= self.data.Len() {
        fail VxtsError(kind: VxtsErrorKind.Truncated)
    }
    b := self.data[self.pos]
    self.pos += 1
    return b
}

VxtsReader.U16(mut self): VxtsError!u16 {
    if self.pos + 2 > self.data.Len() {
        fail VxtsError(kind: VxtsErrorKind.Truncated)
    }
    b0 := u16(self.data[self.pos])
    b1 := u16(self.data[self.pos + 1])
    self.pos += 2
    return b0 | (b1 << VxWireShiftByte1U16)
}

VxtsReader.U32(mut self): VxtsError!u32 {
    if self.pos + 4 > self.data.Len() {
        fail VxtsError(kind: VxtsErrorKind.Truncated)
    }
    b0 := u32(self.data[self.pos])
    b1 := u32(self.data[self.pos + 1])
    b2 := u32(self.data[self.pos + 2])
    b3 := u32(self.data[self.pos + 3])
    self.pos += 4
    return b0 | (b1 << VxWireShiftByte1U32) | (b2 << VxWireShiftByte2U32) | (b3 << VxWireShiftByte3U32)
}

VxtsReader.StrSlice(mut self): VxtsError![]u8 from self.data {
    n_u32 := try self.U32()
    n := Cast[int](n_u32)
    if n < 0 || n > VxtsMaxStringBytes {
        fail VxtsError(kind: VxtsErrorKind.TooLarge)
    }
    if n > self.data.Len() - self.pos {
        fail VxtsError(kind: VxtsErrorKind.Truncated)
    }
    sl := self.data[self.pos..self.pos + n]
    if !simd.ValidUtf8(sl) {
        fail VxtsError(kind: VxtsErrorKind.CorruptPayload)
    }
    self.pos += n
    return sl
}

VxtsReader.StrDup(mut self, a: &Arena): VxtsError!str from a {
    sl := try self.StrSlice()
    s := str.From(sl) else {
        fail VxtsError(kind: VxtsErrorKind.CorruptPayload)
    }
    dup := a.Dup(s) else {
        fail VxtsError(kind: VxtsErrorKind.OutOfMemory)
    }
    return dup
}

VxtsValidateHeader(cur: mut VxtsReader): VxtsError!(decls: int, imports: int, reexports: int) {
    if cur.data.Len() > VxtsMaxBytes {
        fail VxtsError(kind: VxtsErrorKind.TooLarge)
    }
    if cur.data.Len() < VxtsMinPayloadBytes {
        fail VxtsError(kind: VxtsErrorKind.Truncated)
    }
    if cur.data[0] != VxtsMagicByteV || cur.data[1] != VxtsMagicByteX ||
        cur.data[2] != VxtsMagicByteT || cur.data[3] != VxtsMagicByteS {
        fail VxtsError(kind: VxtsErrorKind.BadMagic)
    }
    cur.pos = 4
    ver := try cur.U16()
    res := try cur.U16()
    if ver != VxtsFormatVersion || res != VxtsReservedHeader {
        fail VxtsError(kind: VxtsErrorKind.BadVersion)
    }
    dc := Cast[int](try cur.U32())
    ic := Cast[int](try cur.U32())
    rc := Cast[int](try cur.U32())
    if dc < 0 || ic < 0 || rc < 0 || dc > VxtsMaxDecls || ic > VxtsMaxImports || rc > VxtsMaxReExports {
        fail VxtsError(kind: VxtsErrorKind.TooLarge)
    }
    rem := cur.data.Len() - cur.pos
    if dc > rem / VxtsMinDeclBytes || ic > rem / VxtsMinImportBytes || rc > rem / VxtsMinReExportBytes {
        fail VxtsError(kind: VxtsErrorKind.Truncated)
    }
    min_need := dc * VxtsMinDeclBytes + ic * VxtsMinImportBytes + rc * VxtsMinReExportBytes
    if min_need > rem {
        fail VxtsError(kind: VxtsErrorKind.Truncated)
    }
    return (decls: dc, imports: ic, reexports: rc)
}

/// Validates untrusted `"VXTS"` v1 TypeSummary bytes without allocating (100% G1 panic-free).
export ValidateVxtsBytes(data: []u8): bool {
    _ = ValidateVxtsChecked(data) else {
        return false
    }
    return true
}

ValidateVxtsChecked(data: []u8): VxtsError!void {
    var cur := VxtsReader(data: data, pos: 0)
    hdr := try VxtsValidateHeader(mut cur)
    for _ in 0..hdr.decls {
        fl := try cur.U8()
        if (fl & ~VxtsDeclFlagValidMask) != 0 {
            fail VxtsError(kind: VxtsErrorKind.CorruptPayload)
        }
        name := try cur.StrSlice()
        body := try cur.StrSlice()
        if name.Len() == 0 || body.Len() == 0 {
            fail VxtsError(kind: VxtsErrorKind.CorruptPayload)
        }
    }
    for _ in 0..hdr.imports {
        fl := try cur.U8()
        if (fl & ~VxtsImportFlagValidMask) != 0 {
            fail VxtsError(kind: VxtsErrorKind.CorruptPayload)
        }
        is_ns := (fl & VxtsImportFlagNamespace) != 0
        loc := try cur.StrSlice()
        imp := try cur.StrSlice()
        spec := try cur.StrSlice()
        if loc.Len() == 0 || spec.Len() == 0 || (is_ns && imp.Len() != 0) || (!is_ns && imp.Len() == 0) {
            fail VxtsError(kind: VxtsErrorKind.CorruptPayload)
        }
    }
    for _ in 0..hdr.reexports {
        fl := try cur.U8()
        if (fl & ~VxtsReExportFlagValidMask) != 0 {
            fail VxtsError(kind: VxtsErrorKind.CorruptPayload)
        }
        has_spec := (fl & VxtsReExportFlagHasSpec) != 0
        is_star := (fl & VxtsReExportFlagStar) != 0
        exp := try cur.StrSlice()
        tgt := try cur.StrSlice()
        var spec_len := 0
        if has_spec {
            spec_len = (try cur.StrSlice()).Len()
        }
        if is_star {
            if !has_spec || spec_len == 0 || tgt.Len() != 0 {
                fail VxtsError(kind: VxtsErrorKind.CorruptPayload)
            }
        } else {
            if exp.Len() == 0 || tgt.Len() == 0 || (has_spec && spec_len == 0) {
                fail VxtsError(kind: VxtsErrorKind.CorruptPayload)
            }
        }
    }
    if cur.pos != data.Len() {
        fail VxtsError(kind: VxtsErrorKind.CorruptPayload)
    }
}

/// Encodes `summary` into deterministic `"VXTS"` v1 binary bytes.
export EncodeVxts(a: &Arena, summary: &VxTypeSummary): OutOfMemory![]u8 from a {
    var out := List[u8].New(a)
    try out.Push(VxtsMagicByteV)
    try out.Push(VxtsMagicByteX)
    try out.Push(VxtsMagicByteT)
    try out.Push(VxtsMagicByteS)
    try VxPutU16(mut out, VxtsFormatVersion)
    try VxPutU16(mut out, VxtsReservedHeader)
    try VxPutU32(mut out, Trunc[u32](Cast[u64](summary.decls.Len())))
    try VxPutU32(mut out, Trunc[u32](Cast[u64](summary.imports.Len())))
    try VxPutU32(mut out, Trunc[u32](Cast[u64](summary.reexports.Len())))
    for d in summary.decls {
        var fl: u8 = 0
        if d.is_interface { fl = fl | VxtsDeclFlagInterface }
        if d.is_exported { fl = fl | VxtsDeclFlagExported }
        try out.Push(fl)
        try VxPutLenStr(mut out, d.name)
        try VxPutLenStr(mut out, d.body)
    }
    for imp in summary.imports {
        var fl: u8 = 0
        if imp.is_namespace { fl = fl | VxtsImportFlagNamespace }
        try out.Push(fl)
        try VxPutLenStr(mut out, imp.local_name)
        try VxPutLenStr(mut out, imp.imported_name)
        try VxPutLenStr(mut out, imp.specifier)
    }
    for rx in summary.reexports {
        var fl: u8 = 0
        if rx.specifier.IsSome() { fl = fl | VxtsReExportFlagHasSpec }
        if rx.is_star { fl = fl | VxtsReExportFlagStar }
        try out.Push(fl)
        try VxPutLenStr(mut out, rx.exported_name)
        try VxPutLenStr(mut out, rx.target_name)
        if sp := rx.specifier {
            try VxPutLenStr(mut out, sp)
        }
    }
    return out.Done()[..]
}

/// Decodes and validates an untrusted `"VXTS"` v1 binary payload into an `VxTypeSummary` in `a` (100% G1 panic-free).
export DecodeVxts(a: &Arena, data: []u8): VxtsError!VxTypeSummary from a {
    try ValidateVxtsChecked(data)
    var cur := VxtsReader(data: data, pos: 0)
    hdr := try VxtsValidateHeader(mut cur)
    var decls := List[VxSummaryDecl].New(a)
    for _ in 0..hdr.decls {
        fl := try cur.U8()
        name := try cur.StrDup(a)
        body := try cur.StrDup(a)
        decls.Push(VxSummaryDecl(
            name: name,
            is_interface: (fl & VxtsDeclFlagInterface) != 0,
            is_exported: (fl & VxtsDeclFlagExported) != 0,
            body: body,
            base_off: 0,
        )) else {
            fail VxtsError(kind: VxtsErrorKind.OutOfMemory)
        }
    }
    var imports := List[VxTypeImport].New(a)
    for _ in 0..hdr.imports {
        fl := try cur.U8()
        loc := try cur.StrDup(a)
        imp := try cur.StrDup(a)
        spec := try cur.StrDup(a)
        imports.Push(VxTypeImport(
            local_name: loc,
            imported_name: imp,
            specifier: spec,
            is_namespace: (fl & VxtsImportFlagNamespace) != 0,
            pos: 0,
        )) else {
            fail VxtsError(kind: VxtsErrorKind.OutOfMemory)
        }
    }
    var reexports := List[VxTypeReExport].New(a)
    for _ in 0..hdr.reexports {
        fl := try cur.U8()
        has_spec := (fl & VxtsReExportFlagHasSpec) != 0
        is_star := (fl & VxtsReExportFlagStar) != 0
        exp := try cur.StrDup(a)
        tgt := try cur.StrDup(a)
        var sp: ?str = none
        if has_spec {
            sp = some(try cur.StrDup(a))
        }
        reexports.Push(VxTypeReExport(
            exported_name: exp,
            target_name: tgt,
            specifier: sp,
            is_star: is_star,
            pos: 0,
        )) else {
            fail VxtsError(kind: VxtsErrorKind.OutOfMemory)
        }
    }
    return VxTypeSummary(decls: decls.Done()[..], imports: imports.Done()[..], reexports: reexports.Done()[..])
}

VxMarkNameReachable(
    name: str,
    decls: []VxTypeDeclSpan,
    imports: []VxTypeImport,
    inc_decl: mut []bool,
    inc_imp: mut []bool,
    worklist: mut List[int],
): OutOfMemory!void {
    for i in 0..decls.Len() {
        if decls[i].name == name && !inc_decl[i] {
            inc_decl[i] = true
            try worklist.Push(i)
        }
    }
    for k in 0..imports.Len() {
        if imports[k].local_name == name {
            inc_imp[k] = true
        }
    }
}

VxScanDeclIdentifiers(
    a: &Arena,
    body: []u8,
    decls: []VxTypeDeclSpan,
    imports: []VxTypeImport,
    inc_decl: mut []bool,
    inc_imp: mut []bool,
    worklist: mut List[int],
): OutOfMemory!void {
    var sub := try a.Sub()
    defer sub.Free()
    var lex := Lexer.NewBytes(&sub, body, true, true) else { return }
    lex.SetTs(true)
    var first := true
    for {
        tok := lex.NextToken(LexGoal.Div) else { break }
        if tok.kind == TokenKind.Eof {
            break
        }
        if first {
            first = false
            continue
        }
        if tok.kind == TokenKind.Ident {
            cooked := CookIdentifier(&sub, body, tok) else { continue }
            try VxMarkNameReachable(cooked, decls, imports, inc_decl, inc_imp, worklist)
        }
    }
}

// Builds deterministic `"VXTS"` v1 bytes for a parsed TypeScript module, keeping exported declarations,
// transitively referenced private helper declarations, referenced imports, and valid type re-exports.
// Returns an empty slice when the module has no type exports or re-exports.
BuildVxTypeSummary(
    a: &Arena,
    src_bytes: []u8,
    decls: []VxTypeDeclSpan,
    imports: []VxTypeImport,
    reexports: []VxTypeReExport,
): OutOfMemory![]u8 from a {
    var sub := try a.Sub()
    defer sub.Free()

    // Filter local non-`from` re-exports to those naming a real type decl or import binding,
    // and enforce every `"VXTS"` framing invariant so `BuildVxTypeSummary` never emits invalid bytes.
    var kept_reexports := List[VxTypeReExport].New(&sub)
    for rx in reexports {
        if rx.exported_name.Len() > VxtsMaxStringBytes || rx.target_name.Len() > VxtsMaxStringBytes {
            continue
        }
        if sp := rx.specifier {
            if sp.Len() == 0 || sp.Len() > VxtsMaxStringBytes {
                continue
            }
            if rx.is_star {
                if rx.target_name.Len() == 0 {
                    try kept_reexports.Push(rx)
                }
            } else if rx.exported_name.Len() > 0 && rx.target_name.Len() > 0 {
                try kept_reexports.Push(rx)
            }
            continue
        }
        if rx.is_star || rx.exported_name.Len() == 0 || rx.target_name.Len() == 0 {
            continue
        }
        var found := false
        for d in decls {
            if d.name == rx.target_name {
                found = true
                break
            }
        }
        if !found {
            for imp in imports {
                if imp.local_name == rx.target_name {
                    found = true
                    break
                }
            }
        }
        if found {
            try kept_reexports.Push(rx)
        }
    }

    var any_export := kept_reexports.Len() > 0
    for d in decls {
        if d.is_exported {
            any_export = true
            break
        }
    }
    if !any_export {
        return &VxEmptyBytesArr
    }

    var inc_decl := try sub.Slice[bool](decls.Len())
    var inc_imp := try sub.Slice[bool](imports.Len())
    var worklist := List[int].New(&sub)

    // Seed with exported declarations (plus declaration-merged interface peers of any exported name).
    for i in 0..decls.Len() {
        if decls[i].is_exported {
            try VxMarkNameReachable(decls[i].name, decls, imports, mut inc_decl[..], mut inc_imp[..], mut worklist)
        }
    }
    // Seed with local re-export targets (`export type { Local as Public }`, `export default interface Foo`).
    for rx in kept_reexports.Items() {
        if rx.specifier.IsNone() {
            try VxMarkNameReachable(rx.target_name, decls, imports, mut inc_decl[..], mut inc_imp[..], mut worklist)
        }
    }

    // Transitively walk referenced identifiers inside included declaration bodies.
    var wi := 0
    for wi < worklist.Len() {
        di := worklist.Items()[wi]
        wi += 1
        d := decls[di]
        s := int(d.decl_start)
        e := int(d.decl_end)
        if s >= 0 && e >= s && e <= src_bytes.Len() {
            try VxScanDeclIdentifiers(&sub, src_bytes[s..e], decls, imports, mut inc_decl[..], mut inc_imp[..], mut worklist)
        }
    }

    var out_decls := List[VxSummaryDecl].New(&sub)
    for i in 0..decls.Len() {
        if !inc_decl[i] {
            continue
        }
        d := decls[i]
        if d.name.Len() == 0 || d.name.Len() > VxtsMaxStringBytes {
            continue
        }
        s := int(d.decl_start)
        e := int(d.decl_end)
        if s < 0 || e <= s || e > src_bytes.Len() || (e - s) > VxtsMaxStringBytes {
            continue
        }
        body := str.From(src_bytes[s..e]) else { continue }
        try out_decls.Push(VxSummaryDecl(
            name: d.name,
            is_interface: d.is_interface,
            is_exported: d.is_exported,
            body: body,
            base_off: 0,
        ))
    }
    var out_imports := List[VxTypeImport].New(&sub)
    for k in 0..imports.Len() {
        if !inc_imp[k] {
            continue
        }
        imp := imports[k]
        if imp.local_name.Len() == 0 || imp.local_name.Len() > VxtsMaxStringBytes ||
            imp.specifier.Len() == 0 || imp.specifier.Len() > VxtsMaxStringBytes ||
            imp.imported_name.Len() > VxtsMaxStringBytes {
            continue
        }
        if (imp.is_namespace && imp.imported_name.Len() != 0) || (!imp.is_namespace && imp.imported_name.Len() == 0) {
            continue
        }
        try out_imports.Push(imp)
    }
    if out_decls.Len() == 0 && kept_reexports.Len() == 0 {
        return &VxEmptyBytesArr
    }
    if out_decls.Len() > VxtsMaxDecls || out_imports.Len() > VxtsMaxImports || kept_reexports.Len() > VxtsMaxReExports {
        return &VxEmptyBytesArr
    }
    summary := VxTypeSummary(
        decls: out_decls.Items(),
        imports: out_imports.Items(),
        reexports: kept_reexports.Items(),
    )
    encoded := try EncodeVxts(a, &summary)
    if encoded.Len() > VxtsMaxBytes || !ValidateVxtsBytes(encoded) {
        return &VxEmptyBytesArr
    }
    return encoded
}

/// Parses TypeScript module `ts_source` (skipping `schema<T>()` lowering) with caller-provided
/// `hash_key` and stack bounds, rejecting modules with `canonical_error`, and returns its portable
/// `"VXTS"` v1 binary TypeSummary bytes (or empty `[]u8` if it exports no types or re-exports).
export ExtractTsTypeSummaryWithOptions(
    a: &Arena,
    ts_source: str,
    is_tsx: bool,
    hash_key: HashKey,
    stack_limit: u64,
    stack_reserve: uint,
): VxspError![]u8 from a {
    var sub := try a.Sub()
    defer sub.Free()
    sk := if is_tsx { SourceKind.TsxModule } else { SourceKind.TypeScriptModule }
    psrc := try Source.FromStr(&sub, "<summary.ts>", ts_source, sk, ParseGoal.ModuleGoal)
    var opts := ParseOptions.Default()
    opts.hash_key = hash_key
    opts.stack_limit = stack_limit
    opts.stack_reserve = stack_reserve
    opts.velox_schema_lowering = true
    var no_res := VxNoTypeResolver(unused: 0)
    unit := try ParseSourceInternal(&sub, psrc, opts, mut no_res, true)
    if diag := unit.canonical_error {
        fail ParseError(kind: diag.kind, pos: diag.pos, phase: diag.phase)
    }
    if unit.vx_type_summary.Len() == 0 {
        return &VxEmptyBytesArr
    }
    return try CopyBytesToArena(a, unit.vx_type_summary)
}

/// Parses TypeScript module `ts_source` (skipping `schema<T>()` lowering) and returns its portable
/// `"VXTS"` v1 binary TypeSummary bytes (or empty `[]u8` if it exports no types or re-exports).
export ExtractTsTypeSummary(a: &Arena, ts_source: str, is_tsx: bool): VxspError![]u8 from a {
    def := ParseOptions.Default()
    return try ExtractTsTypeSummaryWithOptions(a, ts_source, is_tsx, def.hash_key, def.stack_limit, def.stack_reserve)
}

// Normalizes a module path (`\` -> `/`, collapses `.` and `..` segments cleanly, strips leading `./`).
VxNormalizeModPath(a: &Arena, raw: str): OutOfMemory!str from a {
    bs := raw.AsBytes()
    if bs.Len() == 0 {
        return ""
    }
    var sub := try a.Sub()
    defer sub.Free()
    is_abs := bs[0] == VxPathSlash || bs[0] == VxPathBackslash
    var seg_starts := List[int].New(&sub)
    var seg_lens := List[int].New(&sub)
    var i := if is_abs { 1 } else { 0 }
    for i < bs.Len() {
        for i < bs.Len() && (bs[i] == VxPathSlash || bs[i] == VxPathBackslash) {
            i += 1
        }
        if i >= bs.Len() {
            break
        }
        start := i
        for i < bs.Len() && bs[i] != VxPathSlash && bs[i] != VxPathBackslash {
            i += 1
        }
        slen := i - start
        if slen == 1 && bs[start] == VxPathDot {
            continue
        }
        if slen == 2 && bs[start] == VxPathDot && bs[start + 1] == VxPathDot {
            if seg_starts.Len() > 0 {
                ls := seg_starts.Items()[seg_starts.Len() - 1]
                ll := seg_lens.Items()[seg_lens.Len() - 1]
                if !(ll == 2 && bs[ls] == VxPathDot && bs[ls + 1] == VxPathDot) {
                    _ = seg_starts.Pop()
                    _ = seg_lens.Pop()
                    continue
                }
            }
            if is_abs {
                continue
            }
        }
        try seg_starts.Push(start)
        try seg_lens.Push(slen)
    }
    var out := List[u8].New(a)
    if is_abs {
        try out.Push(VxPathSlash)
    }
    for k in 0..seg_starts.Len() {
        if k > 0 {
            try out.Push(VxPathSlash)
        }
        st := seg_starts.Items()[k]
        ln := seg_lens.Items()[k]
        for j in 0..ln {
            try out.Push(bs[st + j])
        }
    }
    return str.From(out.Done()[..]) else { "" }
}

VxModDirName(path: str): str from path {
    bs := path.AsBytes()
    var last := -1
    for i in 0..bs.Len() {
        if bs[i] == VxPathSlash || bs[i] == VxPathBackslash {
            last = i
        }
    }
    if last < 0 {
        return ""
    }
    if last == 0 {
        return path[0..1]
    }
    return path[0..last]
}

VxIsRelativeSpec(spec: str): bool {
    bs := spec.AsBytes()
    if bs.Len() >= 2 && bs[0] == VxPathDot && (bs[1] == VxPathSlash || bs[1] == VxPathBackslash) {
        return true
    }
    if bs.Len() >= 3 && bs[0] == VxPathDot && bs[1] == VxPathDot && (bs[2] == VxPathSlash || bs[2] == VxPathBackslash) {
        return true
    }
    return spec == "." || spec == ".."
}

VxHasSuffix(s: str, suf: str): bool {
    sb := s.AsBytes()
    ub := suf.AsBytes()
    if ub.Len() > sb.Len() {
        return false
    }
    off := sb.Len() - ub.Len()
    for i in 0..ub.Len() {
        if sb[off + i] != ub[i] {
            return false
        }
    }
    return true
}

struct VxIndexEntry {
    module_id: str
    vxts: []u8
}

/// Offline pre-built cross-file TypeScript `"VXTS"` TypeSummary index for `"LUMA"` builds and
/// `CompileTsSchemaToVxspWithIndex`.
export view struct VxTypeSummaryIndex {
    a: &Arena
    entries: List[VxIndexEntry]
}

/// Creates an empty `VxTypeSummaryIndex` backed by arena `a`.
export VxTypeSummaryIndex.New(a: &Arena): VxTypeSummaryIndex from a {
    return VxTypeSummaryIndex(a: a, entries: List[VxIndexEntry].New(a))
}

/// Returns the number of registered modules in `self`.
export VxTypeSummaryIndex.Len(&self): int {
    return self.entries.Len()
}

/// Validates and registers raw `"VXTS"` v1 binary bytes under canonicalized `module_id` (100% G1 panic-free).
export VxTypeSummaryIndex.AddVxts(mut self, module_id: str, vxts_bytes: []u8): VxtsError!void {
    try ValidateVxtsChecked(vxts_bytes)
    norm := VxNormalizeModPath(self.a, module_id) else {
        fail VxtsError(kind: VxtsErrorKind.OutOfMemory)
    }
    copied := self.a.Slice[u8](vxts_bytes.Len()) else {
        fail VxtsError(kind: VxtsErrorKind.OutOfMemory)
    }
    for j in 0..vxts_bytes.Len() {
        copied[j] = vxts_bytes[j]
    }
    self.entries.Push(VxIndexEntry(module_id: norm, vxts: copied[..])) else {
        fail VxtsError(kind: VxtsErrorKind.OutOfMemory)
    }
}

/// Parses TypeScript source `ts_source` to extract its `"VXTS"` v1 summary and registers it under `module_id`.
export VxTypeSummaryIndex.AddSource(mut self, module_id: str, ts_source: str, is_tsx: bool): VxspError!void {
    var sub := try self.a.Sub()
    defer sub.Free()
    var raw := try ExtractTsTypeSummary(&sub, ts_source, is_tsx)
    if raw.Len() == 0 {
        empty := VxTypeSummary.Empty()
        raw = try EncodeVxts(&sub, &empty)
    }
    norm := try VxNormalizeModPath(self.a, module_id)
    copied := try self.a.Slice[u8](raw.Len())
    for j in 0..raw.Len() {
        copied[j] = raw[j]
    }
    try self.entries.Push(VxIndexEntry(module_id: norm, vxts: copied[..]))
}

/// Returns the registered `"VXTS"` bytes for `module_id` (latest entry wins), or `none`.
export VxTypeSummaryIndex.GetVxts(&self, module_id: str): ?[]u8 from self {
    items := self.entries.Items()
    var i := items.Len()
    for i > 0 {
        i -= 1
        if items[i].module_id == module_id {
            return some(items[i].vxts)
        }
    }
    return none
}

VxTypeSummaryIndex.FindCandidate(&self, a: &Arena, cand: str): OutOfMemory!?str from a {
    if self.GetVxts(cand).IsSome() {
        return some(try a.Dup(cand))
    }
    // TypeScript ESM `.js` -> `.ts` / `.mjs` -> `.mts` / `.jsx` -> `.tsx` specifier mapping.
    if VxHasSuffix(cand, VxExtJs) {
        stem := cand[0..cand.Len() - VxExtJs.Len()]
        ts_c := try a.Fmt("{s}.ts", (s: stem))
        if self.GetVxts(ts_c).IsSome() { return some(ts_c) }
        tsx_c := try a.Fmt("{s}.tsx", (s: stem))
        if self.GetVxts(tsx_c).IsSome() { return some(tsx_c) }
    } else if VxHasSuffix(cand, VxExtMjs) {
        stem := cand[0..cand.Len() - VxExtMjs.Len()]
        mts_c := try a.Fmt("{s}.mts", (s: stem))
        if self.GetVxts(mts_c).IsSome() { return some(mts_c) }
    } else if VxHasSuffix(cand, VxExtJsx) {
        stem := cand[0..cand.Len() - VxExtJsx.Len()]
        tsx_c := try a.Fmt("{s}.tsx", (s: stem))
        if self.GetVxts(tsx_c).IsSome() { return some(tsx_c) }
    }
    // Extensionless and directory barrel fallbacks (`.ts`, `.tsx`, `.mts`, `/index.ts`, `/index.tsx`).
    ts_ext := try a.Fmt("{s}.ts", (s: cand))
    if self.GetVxts(ts_ext).IsSome() { return some(ts_ext) }
    tsx_ext := try a.Fmt("{s}.tsx", (s: cand))
    if self.GetVxts(tsx_ext).IsSome() { return some(tsx_ext) }
    mts_ext := try a.Fmt("{s}.mts", (s: cand))
    if self.GetVxts(mts_ext).IsSome() { return some(mts_ext) }
    idx_ts := try a.Fmt("{s}/index.ts", (s: cand))
    if self.GetVxts(idx_ts).IsSome() { return some(idx_ts) }
    idx_tsx := try a.Fmt("{s}/index.tsx", (s: cand))
    if self.GetVxts(idx_tsx).IsSome() { return some(idx_tsx) }
    return none
}

/// Resolves import `specifier` relative to `referrer_id` against registered summaries in `self`.
export VxTypeSummaryIndex.ResolveModuleIdReadOnly(&self, a: &Arena, referrer_id: str, specifier: str): OutOfMemory!?str from a {
    if specifier.Len() == 0 {
        return none
    }
    var sub := try a.Sub()
    defer sub.Free()
    if VxIsRelativeSpec(specifier) {
        ref_norm := try VxNormalizeModPath(&sub, referrer_id)
        dir := VxModDirName(ref_norm)
        joined := if dir.Len() > 0 {
            if dir == "/" { try sub.Fmt("/{sp}", (sp: specifier)) } else { try sub.Fmt("{d}/{sp}", (d: dir, sp: specifier)) }
        } else {
            specifier
        }
        cand := try VxNormalizeModPath(&sub, joined)
        if hit := try self.FindCandidate(a, cand) {
            return some(hit)
        }
        // Exact verbatim fallback ONLY when the caller literally registered `specifier` (e.g. `"../dto.ts"`).
        if specifier != cand && self.GetVxts(specifier).IsSome() {
            return some(try a.Dup(specifier))
        }
        return none
    }
    norm := try VxNormalizeModPath(&sub, specifier)
    if hit := try self.FindCandidate(a, norm) {
        return some(hit)
    }
    return none
}

/// Decodes the registered `VxTypeSummary` for canonical `module_id` into `a`, or `none` if absent.
export VxTypeSummaryIndex.LoadTypeSummaryReadOnly(&self, a: &Arena, module_id: str): OutOfMemory!?VxTypeSummary from a {
    raw := self.GetVxts(module_id) else {
        return none
    }
    decoded := DecodeVxts(a, raw) else err {
        return match err {
            VxtsError(kind) {
                if kind == VxtsErrorKind.OutOfMemory { fail OutOfMemory }
                none
            }
        }
    }
    return some(decoded)
}

VxHashU32LE(st: mut hash.Blake3State, v: u32) {
    buf: [4]u8 = [
        Trunc[u8](v & VxWireByteMaskU32),
        Trunc[u8]((v >> VxWireShiftByte1U32) & VxWireByteMaskU32),
        Trunc[u8]((v >> VxWireShiftByte2U32) & VxWireByteMaskU32),
        Trunc[u8]((v >> VxWireShiftByte3U32) & VxWireByteMaskU32),
    ]
    st.Bytes(&buf)
}

/// Computes a deterministic domain-separated, length-prefixed BLAKE3 fingerprint over all unique
/// summaries registered in `self` (order-independent, latest entry wins per `module_id`) for `"LUMA"`
/// cache key invalidation.
export VxTypeSummaryIndex.Fingerprint(&self): [32]u8 {
    items := self.entries.Items()
    n := items.Len()
    var st := hash.Blake3State.New()
    st.Bytes(VxFingerDomainTag.AsBytes())
    var prev_best := ""
    var has_prev := false
    var unique_count: u32 = 0
    for _ in 0..n {
        var best_idx := -1
        for i in 0..n {
            id := items[i].module_id
            if has_prev && VxCompareUtf8(id, prev_best) <= 0 {
                continue
            }
            if best_idx < 0 {
                best_idx = i
            } else {
                cmp := VxCompareUtf8(id, items[best_idx].module_id)
                // Latest entry wins if `module_id` was overwritten via repeated `AddVxts`/`AddSource`.
                if cmp < 0 || cmp == 0 {
                    best_idx = i
                }
            }
        }
        if best_idx < 0 {
            break
        }
        prev_best = items[best_idx].module_id
        has_prev = true
        unique_count = unique_count +% 1
        VxHashU32LE(mut st, Trunc[u32](Cast[u64](items[best_idx].module_id.Len())))
        st.Bytes(items[best_idx].module_id.AsBytes())
        VxHashU32LE(mut st, Trunc[u32](Cast[u64](items[best_idx].vxts.Len())))
        st.Bytes(items[best_idx].vxts)
    }
    VxHashU32LE(mut st, unique_count)
    return st.Sum()
}

// Adapter implementing `VxTypeResolver` over a shared `&VxTypeSummaryIndex` (used by `ParseOptions.vx_type_index`).
view struct VxIndexResolver {
    index: &VxTypeSummaryIndex
}

impl VxTypeResolver for VxIndexResolver {
    ResolveModuleId(mut self, a: &Arena, referrer_id: str, specifier: str): OutOfMemory!?str from a {
        return try self.index.ResolveModuleIdReadOnly(a, referrer_id, specifier)
    }

    LoadTypeSummary(mut self, a: &Arena, module_id: str): OutOfMemory!?VxTypeSummary from a {
        return try self.index.LoadTypeSummaryReadOnly(a, module_id)
    }
}

impl VxTypeResolver for VxTypeSummaryIndex {
    ResolveModuleId(mut self, a: &Arena, referrer_id: str, specifier: str): OutOfMemory!?str from a {
        return try self.ResolveModuleIdReadOnly(a, referrer_id, specifier)
    }

    LoadTypeSummary(mut self, a: &Arena, module_id: str): OutOfMemory!?VxTypeSummary from a {
        return try self.LoadTypeSummaryReadOnly(a, module_id)
    }
}
