// Why: Opt-in TypeScript annotation, type-declaration, and type-only import metadata collected during Prism parsing for first-party static type checking.
// What: `TsAnnotKind`, `TsAnnotFlag*`, `TsAnnotSpan`, `TsDeclKind`, `TsDeclSpan`, `TsImportRecord`, `TsUnitMeta`, and `Parser` recording/adoption helpers.
// How: Guarded by `opts.collect_ts_meta` (default `false`) so runtime JS/TS parsing pays zero allocation overhead; `Parser.Mark`/`Rewind` and `TsDropBody` truncate metadata lists on backtrack or erased overloads.

/// Kind of TypeScript type annotation or type-level expression recorded on `ParseUnit.ts_meta`.
export enum TsAnnotKind: u8 {
    /// Variable or lexical declarator annotation (`const x: T = ...`), keyed by pattern `pos`.
    VarBinding = 0
    /// Formal parameter annotation (`(a?: T)` / `(...rest: T)`), keyed by param pattern `pos`.
    Param = 1
    /// Function, method, or arrow return type annotation (`: R`), keyed by body `start_pos` and `body_id`.
    ReturnType = 2
    /// Function, method, arrow, or class type parameter list (`<T, U extends V>`).
    TypeParams = 3
    /// Class field annotation (`x?: T`), keyed by `ClassField.pos` (or key `pos` for erased fields).
    ClassField = 4
    /// Type assertion (`expr as T`, `expr as const`, or `<T>expr`), keyed by operand `pos`.
    AsExpr = 5
    /// Satisfies expression (`expr satisfies T`), keyed by operand `pos`.
    SatisfiesExpr = 6
    /// Explicit call or constructor type arguments (`f<T>(...)` / `new C<T>(...)`), keyed by callee `pos`.
    CallTypeArgs = 7
    /// Catch clause parameter annotation (`catch (e: T)`), keyed by catch param `pos`.
    CatchParam = 8
    /// Non-null assertion (`expr!`), keyed by operand `pos`.
    NonNullExpr = 9
    /// Class `extends Base<T>` type arguments / `implements I1, I2`, keyed by class `pos`.
    ClassHeritage = 10
}

/// Optional parameter or optional class field (`?`).
export const TsAnnotFlagOptional: u16 = 1
/// Rest parameter (`...`).
export const TsAnnotFlagRest: u16 = 2
/// `as const` assertion (`type_start == type_end`).
export const TsAnnotFlagAsConst: u16 = 4
/// Definite assignment assertion (`!`) on binding or class field.
export const TsAnnotFlagDefinite: u16 = 8
/// Erased ambient/abstract class field (`declare x: T` / `abstract x: T`).
export const TsAnnotFlagErasedMember: u16 = 16

/// Source byte span of a TypeScript annotation attached to an AST node or body.
export struct TsAnnotSpan {
    /// Annotation category.
    export kind: TsAnnotKind
    /// Bitmask of `TsAnnotFlag*`.
    export flags: u16
    /// Owning `BodyRecord.body_id` (updated when arrow headers are adopted into the arrow body).
    export body_id: u32
    /// Source byte offset of the owning pattern, expression, class, or function body head.
    export owner_pos: u32
    /// Start byte offset of the type syntax in `ParseUnit.source_bytes` (`0` when optional-only `?`).
    export type_start: u32
    /// Exclusive end byte offset of the type syntax in `ParseUnit.source_bytes`.
    export type_end: u32
}

/// Kind of erased TypeScript type or ambient declaration recorded on `ParseUnit.ts_meta`.
export enum TsDeclKind: u8 {
    /// `[export] [declare] type Name<T> = ...`
    TypeAlias = 0
    /// `[export] [declare] interface Name<T> extends ... { ... }`
    Interface = 1
    /// `[export] declare var|let|const ...`
    AmbientVar = 2
    /// `[export] declare function name<T>(...): R`
    AmbientFn = 3
    /// `[export] declare [abstract] class Name<T> { ... }`
    AmbientClass = 4
    /// `declare module "spec" { ... }`
    AmbientModule = 5
    /// `declare global { ... }`
    AmbientGlobal = 6
    /// `[export] declare [const] enum Name { ... }`
    AmbientEnum = 7
    /// `[export] declare namespace Name { ... }`
    AmbientNamespace = 8
}

/// Source byte span of an erased TypeScript declaration.
export struct TsDeclSpan {
    /// Declaration category.
    export kind: TsDeclKind
    /// Owning `BodyRecord.body_id`.
    export body_id: u32
    /// True iff preceded by `export`.
    export exported: bool
    /// True iff `export default interface ...`.
    export is_default: bool
    /// Inclusive start byte offset in `ParseUnit.source_bytes`.
    export start: u32
    /// Exclusive end byte offset in `ParseUnit.source_bytes`.
    export end: u32
    /// Start byte offset of declared identifier name (if applicable; `0` otherwise).
    export name_start: u32
    /// Byte length of declared identifier name (`0` if not applicable).
    export name_len: u32
}

/// Source byte span of a type-only `import type` or `export type` statement.
export struct TsImportRecord {
    /// True for `import type` / `export type`.
    export is_type_only: bool
    /// True for `export type`, false for `import type`.
    export is_export: bool
    /// Source byte offset of the `import` / `export` keyword.
    export pos: u32
    /// Start byte offset of the module specifier string token (`0` if no `from "..."`).
    export spec_start: u32
    /// Exclusive end byte offset of the module specifier string token (`0` if no `from "..."`).
    export spec_end: u32
    /// Start byte offset of the import/export clause after `type`.
    export clause_start: u32
    /// Exclusive end byte offset of the import/export clause before `from` / `;`.
    export clause_end: u32
}

const EmptyTsAnnotArr: [0]TsAnnotSpan = []
const EmptyTsDeclArr: [0]TsDeclSpan = []
const EmptyTsImportArr: [0]TsImportRecord = []

/// Opt-in TypeScript side-table attached to `ParseUnit` when `ParseOptions.collect_ts_meta` is true.
export struct TsUnitMeta {
    /// Recorded type annotations, type parameters, assertions, and call type arguments.
    export annots: []TsAnnotSpan
    /// Recorded erased `type`, `interface`, and `declare` declarations.
    export decls: []TsDeclSpan
    /// Recorded erased `import type` and `export type` statements.
    export imports: []TsImportRecord
}

/// Empty `TsUnitMeta` returned when `collect_ts_meta` is false or no TS metadata was recorded.
export TsUnitMeta.Empty(): TsUnitMeta {
    return TsUnitMeta(
        annots: &EmptyTsAnnotArr,
        decls: &EmptyTsDeclArr,
        imports: &EmptyTsImportArr,
    )
}

// Records a TypeScript annotation span when `collect_ts_meta` is enabled.
Parser.TsRecordAnnot(
    mut self,
    kind: TsAnnotKind,
    flags: u16,
    owner_pos: u32,
    type_start: u32,
    type_end: u32,
): OutOfMemory!void {
    if !self.opts.collect_ts_meta {
        return
    }
    try self.ts_annots.Push(TsAnnotSpan(
        kind: kind,
        flags: flags,
        body_id: self.CurBody().body_id,
        owner_pos: owner_pos,
        type_start: type_start,
        type_end: type_end,
    ))
}

// Records an erased TypeScript declaration span when `collect_ts_meta` is enabled.
Parser.TsRecordDecl(
    mut self,
    kind: TsDeclKind,
    exported: bool,
    is_default: bool,
    start: u32,
    end: u32,
    name_start: u32,
    name_len: u32,
): OutOfMemory!void {
    if !self.opts.collect_ts_meta {
        return
    }
    try self.ts_decls.Push(TsDeclSpan(
        kind: kind,
        body_id: self.CurBody().body_id,
        exported: exported,
        is_default: is_default,
        start: start,
        end: end,
        name_start: name_start,
        name_len: name_len,
    ))
}

// Records an erased `import type` or `export type` statement when `collect_ts_meta` is enabled.
Parser.TsRecordImport(
    mut self,
    is_type_only: bool,
    is_export: bool,
    pos: u32,
    spec_start: u32,
    spec_end: u32,
    clause_start: u32,
    clause_end: u32,
): OutOfMemory!void {
    if !self.opts.collect_ts_meta {
        return
    }
    try self.ts_imports.Push(TsImportRecord(
        is_type_only: is_type_only,
        is_export: is_export,
        pos: pos,
        spec_start: spec_start,
        spec_end: spec_end,
        clause_start: clause_start,
        clause_end: clause_end,
    ))
}

// Reassigns arrow parameter, return-type, type-parameter, and default-expression annotations
// collected in `parent_id` since `mark` to the newly created arrow body `arrow_id`.
Parser.TsAdoptArrowAnnots(mut self, mark: int, parent_id: u32, arrow_id: u32, arrow_head_start: u32) {
    if !self.opts.collect_ts_meta || mark >= self.ts_annots.Len() {
        return
    }
    items := self.ts_annots.ItemsMut()
    for i in mark..items.Len() {
        if items[i].body_id == parent_id {
            items[i].body_id = arrow_id
            if items[i].kind == TsAnnotKind.ReturnType || items[i].kind == TsAnnotKind.TypeParams {
                items[i].owner_pos = arrow_head_start
            }
        }
    }
}
