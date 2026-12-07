// WebAssembly Core 2.0 + SIMD128 module types, errors, limits, and inspection helpers.
// 100% pure safe Mk (zero unsafe); owned module structures are linear + Free + Send + Share.

/// Maximum accepted Wasm binary size in bytes (1 GiB, fits u32 offsets cleanly).
export const MaxModuleBytes: int = 1024 * 1024 * 1024

/// Maximum number of type definitions in a module (DoS cap).
export const MaxTypes: u32 = 1_000_000

/// Maximum number of functions (imported + defined) in a module (DoS cap).
export const MaxFuncs: u32 = 1_000_000

/// Maximum number of tables (imported + defined) in a module (DoS cap).
export const MaxTables: u32 = 100_000

/// Maximum number of memories when multi-memory is enabled (Core 2.0 enforces <= 1).
export const MaxMemories: u32 = 100

/// Maximum number of globals (imported + defined) in a module (DoS cap).
export const MaxGlobals: u32 = 1_000_000

/// Maximum number of imports in a module (DoS cap).
export const MaxImports: u32 = 1_000_000

/// Maximum number of exports in a module (DoS cap).
export const MaxExports: u32 = 1_000_000

/// Maximum number of element segments in a module (DoS cap).
export const MaxElements: u32 = 100_000

/// Maximum number of data segments in a module (DoS cap).
export const MaxDataSegments: u32 = 100_000

/// Maximum number of custom sections stored in a module (DoS cap).
export const MaxCustomSections: u32 = 100_000

/// Maximum parameters in a single function type (DoS cap).
export const MaxFuncParams: u32 = 1_000

/// Maximum results in a single function type (DoS cap).
export const MaxFuncResults: u32 = 1_000

/// Maximum local variables (excluding parameters) in a single function body (DoS cap).
export const MaxLocals: u32 = 50_000

/// Maximum structured control-flow nesting depth in a function body (DoS cap).
export const MaxNestingDepth: int = 4_096

/// Maximum explicit targets in a single `br_table` instruction (DoS cap).
export const MaxBrTableTargets: u32 = 100_000

/// Maximum linear memory size in 64 KiB pages (65,536 pages = 4 GiB, Wasm Core 2.0).
export const MaxMemoryPages: u32 = 65_536

/// Maximum UTF-8 byte length of a Wasm identifier name (DoS cap).
export const MaxNameBytes: u32 = 100_000

/// Maximum operations in a single constant expression (DoS cap).
export const MaxConstExprOps: int = 4_096

/// Maximum value-stack depth during validation of a single function body (DoS cap).
export const MaxValStackDepth: int = 1_000_000

/// Binary decoding error with byte offset in the input module and spec diagnostic message.
export error WasmDecodeError(offset: u32, message: str)

/// Static validation error with byte offset in the input module and spec diagnostic message.
export error WasmValidateError(offset: u32, message: str)

/// Combined error set returned by Wasm decoding and validation APIs.
export type WasmError = WasmDecodeError | WasmValidateError | OutOfMemory

/// Returns the byte offset associated with a `WasmError` (0 for `OutOfMemory`).
export WasmErrorOffset(e: WasmError): u32 {
    return match e {
        WasmDecodeError(offset, message: _) { offset }
        WasmValidateError(offset, message: _) { offset }
        OutOfMemory { 0 }
    }
}

/// Returns the static diagnostic message associated with a `WasmError`.
export WasmErrorMessage(e: WasmError): str {
    return match e {
        WasmDecodeError(offset: _, message) { message }
        WasmValidateError(offset: _, message) { message }
        OutOfMemory { "out of memory" }
    }
}

/// Returns true iff `e` is a `WasmDecodeError`.
export IsDecodeError(e: WasmError): bool {
    return match e {
        WasmDecodeError(offset: _, message: _) { true }
        WasmValidateError(offset: _, message: _) { false }
        OutOfMemory { false }
    }
}

/// Returns true iff `e` is a `WasmValidateError`.
export IsValidateError(e: WasmError): bool {
    return match e {
        WasmDecodeError(offset: _, message: _) { false }
        WasmValidateError(offset: _, message: _) { true }
        OutOfMemory { false }
    }
}

/// Feature flags controlling Wasm decoding and validation (defaults to Core 2.0 + SIMD128 + tail calls + extended-const).
export struct ValidateOptions {
    /// Allow more than one linear memory and multi-memory immediates (Core 2.0 default: false).
    export multi_memory: bool
    /// Allow `return_call` (0x12) and `return_call_indirect` (0x13) tail-call instructions.
    export tail_call: bool
    /// Allow `v128` value type and `0xFD` SIMD128 instructions.
    export simd128: bool
    /// Allow `i32.{add,sub,mul}` and `i64.{add,sub,mul}` in constant expressions.
    export extended_const: bool
}

/// Returns the default Octavian WebAssembly Core 2.0 + SIMD128 + tail-call + extended-const validation options.
export ValidateOptions.Default(): ValidateOptions {
    return ValidateOptions(
        multi_memory: false,
        tail_call: true,
        simd128: true,
        extended_const: true,
    )
}

/// WebAssembly Core 2.0 + SIMD128 value types (Section 2.3.4).
export enum ValType {
    /// 32-bit integer (`0x7F`).
    I32
    /// 64-bit integer (`0x7E`).
    I64
    /// 32-bit IEEE 754 float (`0x7D`).
    F32
    /// 64-bit IEEE 754 float (`0x7C`).
    F64
    /// 128-bit SIMD vector (`0x7B`).
    V128
    /// Function reference (`0x70`).
    FuncRef
    /// Host/external reference (`0x6F`).
    ExternRef
}

// Static singleton slice backing `WasmModule.BlockSig` for single-value block types without allocating.
const SingleValTypes: [7]ValType = [
    ValType.I32,
    ValType.I64,
    ValType.F32,
    ValType.F64,
    ValType.V128,
    ValType.FuncRef,
    ValType.ExternRef,
]

// Returns the index of `t` inside `SingleValTypes`.
ValTypeSlot(t: ValType): int {
    return match t {
        .I32 { 0 }
        .I64 { 1 }
        .F32 { 2 }
        .F64 { 3 }
        .V128 { 4 }
        .FuncRef { 5 }
        .ExternRef { 6 }
    }
}

/// Decodes a binary `valtype` byte (Section 5.3.4), or returns `none` if invalid.
export ValType.FromByte(b: u8): ?ValType {
    return match b {
        0x7F { some(ValType.I32) }
        0x7E { some(ValType.I64) }
        0x7D { some(ValType.F32) }
        0x7C { some(ValType.F64) }
        0x7B { some(ValType.V128) }
        0x70 { some(ValType.FuncRef) }
        0x6F { some(ValType.ExternRef) }
        _ { none }
    }
}

/// Encodes a `ValType` to its canonical binary encoding byte.
export ValType.ToByte(self): u8 {
    return match self {
        .I32 { 0x7F }
        .I64 { 0x7E }
        .F32 { 0x7D }
        .F64 { 0x7C }
        .V128 { 0x7B }
        .FuncRef { 0x70 }
        .ExternRef { 0x6F }
    }
}

/// Returns true iff `self` is a reference type (`funcref` or `externref`).
export ValType.IsRef(self): bool {
    return self == ValType.FuncRef || self == ValType.ExternRef
}

/// Returns true iff `self` is a scalar number type (`i32`, `i64`, `f32`, or `f64`).
export ValType.IsNum(self): bool {
    return match self {
        .I32 { true }
        .I64 { true }
        .F32 { true }
        .F64 { true }
        .V128 { false }
        .FuncRef { false }
        .ExternRef { false }
    }
}

/// Returns true iff `self` is the `v128` vector type.
export ValType.IsVec(self): bool {
    return self == ValType.V128
}

/// WebAssembly Core 2.0 reference types (Section 2.3.3).
export enum RefType {
    /// Function reference (`0x70`).
    FuncRef
    /// Host/external reference (`0x6F`).
    ExternRef
}

/// Decodes a binary `reftype` byte (`0x70` or `0x6F`), or returns `none`.
export RefType.FromByte(b: u8): ?RefType {
    return match b {
        0x70 { some(RefType.FuncRef) }
        0x6F { some(RefType.ExternRef) }
        _ { none }
    }
}

/// Converts a `RefType` to the corresponding `ValType`.
export RefType.ToValType(self): ValType {
    return match self {
        .FuncRef { ValType.FuncRef }
        .ExternRef { ValType.ExternRef }
    }
}

/// Structured block type immediate for `block`, `loop`, and `if` (Section 5.4.1).
export enum BlockType {
    /// Empty block type `[] -> []` (`0x40`).
    Empty
    /// Inline single-result block type `[] -> [t]`.
    Val(val_type: ValType)
    /// Indexed function type from the module's Type section.
    TypeIdx(idx: u32)
}

/// Memory or table size limits (Section 2.3.6).
export struct Limits {
    /// Minimum size (pages for memory, elements for table).
    export min: u32
    /// Optional inclusive maximum size.
    export max: ?u32
}

/// Table type descriptor (Section 2.3.8).
export struct TableType {
    /// Element reference type (`funcref` or `externref`).
    export elem_type: RefType
    /// Table element limits.
    export limits: Limits
}

/// Linear memory type descriptor (Section 2.3.7).
export struct MemType {
    /// Memory page limits (64 KiB per page).
    export limits: Limits
}

/// Global variable type descriptor (Section 2.3.9).
export struct GlobalType {
    /// Value type held by the global.
    export val_type: ValType
    /// True iff the global is mutable (`var`).
    export mutable: bool
}

/// Function signature `[params...] -> [results...]` (Section 2.3.5).
export linear struct FuncType {
    /// Parameter value types in order.
    export params: HeapList[ValType]
    /// Result value types in order.
    export results: HeapList[ValType]
}

impl Free for FuncType {
    Free(self, a: &Alloc) {
        FuncType(params, results) := self
        params.Free(a)
        results.Free(a)
    }
}

/// Kind and type descriptor of an imported entity (Section 5.5.5).
export enum ImportDesc {
    /// Function import referencing a type index in the Type section.
    Func(type_idx: u32)
    /// Table import with its table type.
    Table(table: TableType)
    /// Linear memory import with its memory type.
    Memory(mem: MemType)
    /// Global variable import with its global type.
    Global(global: GlobalType)
}

/// Module import entry (Section 2.5.11).
export linear struct Import {
    /// Imported module name (validated UTF-8).
    export module_name: HeapText
    /// Imported entity name (validated UTF-8).
    export name: HeapText
    /// Imported entity descriptor.
    export desc: ImportDesc
    /// Byte offset of this import in the binary module.
    export offset: u32
}

impl Free for Import {
    Free(self, a: &Alloc) {
        Import(module_name, name, desc: _, offset: _) := self
        module_name.Free(a)
        name.Free(a)
    }
}

/// Kind of an exported entity (Section 5.5.10).
export enum ExportKind {
    /// Function export (`0x00`).
    Func
    /// Table export (`0x01`).
    Table
    /// Memory export (`0x02`).
    Memory
    /// Global export (`0x03`).
    Global
}

/// Module export entry (Section 2.5.10).
export linear struct Export {
    /// Exported name (validated UTF-8, unique across module).
    export name: HeapText
    /// Exported entity kind.
    export kind: ExportKind
    /// Index in the entity's index space.
    export index: u32
    /// Byte offset of this export in the binary module.
    export offset: u32
}

impl Free for Export {
    Free(self, a: &Alloc) {
        Export(name, kind: _, index: _, offset: _) := self
        name.Free(a)
    }
}

/// Single constant-expression instruction (Core 2.0 + SIMD128 + extended-const).
export enum ConstOp {
    /// `i32.const val`.
    I32Const(val: i32)
    /// `i64.const val`.
    I64Const(val: i64)
    /// `f32.const bits` (IEEE 754 bit pattern).
    F32Const(bits: u32)
    /// `f64.const bits` (IEEE 754 bit pattern).
    F64Const(bits: u64)
    /// `v128.const bytes` (16 raw little-endian lane bytes).
    V128Const(bytes: [16]u8)
    /// `ref.null ref_type`.
    RefNull(ref_type: RefType)
    /// `ref.func func_idx`.
    RefFunc(func_idx: u32)
    /// `global.get global_idx`.
    GlobalGet(global_idx: u32)
    /// `i32.add` (extended-const).
    I32Add
    /// `i32.sub` (extended-const).
    I32Sub
    /// `i32.mul` (extended-const).
    I32Mul
    /// `i64.add` (extended-const).
    I64Add
    /// `i64.sub` (extended-const).
    I64Sub
    /// `i64.mul` (extended-const).
    I64Mul
}

/// Decoded constant expression (global initializer, active offset, or element initializer).
export linear struct ConstExpr {
    /// Sequence of constant operations preceding the terminating `end` (0x0B).
    export ops: HeapList[ConstOp]
    /// Byte offset of the first instruction of this expression.
    export offset: u32
}

impl Free for ConstExpr {
    Free(self, a: &Alloc) {
        ConstExpr(ops, offset: _) := self
        ops.Free(a)
    }
}

/// Defined global variable entry (Section 2.5.6).
export linear struct GlobalDef {
    /// Value type and mutability.
    export global_type: GlobalType
    /// Constant initializer expression.
    export init: ConstExpr
    /// Byte offset of this global definition.
    export offset: u32
}

impl Free for GlobalDef {
    Free(self, a: &Alloc) {
        GlobalDef(global_type: _, init, offset: _) := self
        init.Free(a)
    }
}

/// Mode of an element segment (Section 2.5.7).
export enum ElemModeKind {
    /// Passive element segment (used by `table.init` / `elem.drop`).
    Passive
    /// Active element segment (copied into a table at instantiation).
    Active
    /// Declarative element segment (declares function references only).
    Declarative
}

/// Element segment entry (Section 2.5.7 / 5.5.12).
export linear struct ElemSegment {
    /// Passive, active, or declarative mode.
    export mode: ElemModeKind
    /// Target table index (meaningful iff `mode == ElemModeKind.Active`).
    export table_idx: u32
    /// Table offset expression (non-empty iff `mode == ElemModeKind.Active`).
    export offset_expr: ConstExpr
    /// Reference type of elements in this segment.
    export elem_type: RefType
    /// Element initializer expressions (flags 0..3 are normalized to single-op `ConstOp.RefFunc`).
    export init_exprs: HeapList[ConstExpr]
    /// Byte offset of this element segment.
    export offset: u32
}

impl Free for ElemSegment {
    Free(self, a: &Alloc) {
        ElemSegment(mode: _, table_idx: _, offset_expr, elem_type: _, init_exprs, offset: _) := self
        offset_expr.Free(a)
        init_exprs.Free(a)
    }
}

/// Mode of a data segment (Section 2.5.8).
export enum DataModeKind {
    /// Passive data segment (used by `memory.init` / `data.drop`).
    Passive
    /// Active data segment (copied into linear memory at instantiation).
    Active
}

/// Data segment entry (Section 2.5.8 / 5.5.14).
export linear struct DataSegment {
    /// Passive or active mode.
    export mode: DataModeKind
    /// Target memory index (meaningful iff `mode == DataModeKind.Active`).
    export mem_idx: u32
    /// Memory byte offset expression (non-empty iff `mode == DataModeKind.Active`).
    export offset_expr: ConstExpr
    /// Raw data payload bytes.
    export data: HeapList[u8]
    /// Byte offset of this data segment.
    export offset: u32
}

impl Free for DataSegment {
    Free(self, a: &Alloc) {
        DataSegment(mode: _, mem_idx: _, offset_expr, data, offset: _) := self
        offset_expr.Free(a)
        data.Free(a)
    }
}

/// Compact run of local variable declarations of one `ValType` (Section 5.5.13).
export struct LocalDecl {
    /// Number of locals in this run.
    export count: u32
    /// Value type of each local in this run.
    export val_type: ValType
}

/// Decoded function body storing local runs and raw bytecode for streaming execution/JITs.
export linear struct FuncBody {
    /// Local variable runs (excluding function parameters).
    export locals: HeapList[LocalDecl]
    /// Checked sum of `locals[i].count` (excluding function parameters).
    export total_locals: u32
    /// Raw instruction bytes up to and including the function's final `0x0B` (`end`).
    export code: HeapList[u8]
    /// Byte offset in the original module where `code[0]` starts.
    export body_offset: u32
}

impl Free for FuncBody {
    Free(self, a: &Alloc) {
        FuncBody(locals, total_locals: _, code, body_offset: _) := self
        locals.Free(a)
        code.Free(a)
    }
}

/// Decoded custom section (Section 5.5.3).
export linear struct CustomSection {
    /// Custom section name (validated UTF-8).
    export name: HeapText
    /// Uninterpreted payload bytes following the name.
    export data: HeapList[u8]
    /// Byte offset of this custom section in the binary module.
    export offset: u32
}

impl Free for CustomSection {
    Free(self, a: &Alloc) {
        CustomSection(name, data, offset: _) := self
        name.Free(a)
        data.Free(a)
    }
}

/// Decoded, self-contained immutable WebAssembly module IR owned on an allocator.
export linear struct WasmModule {
    /// Type section function signatures.
    export types: HeapList[FuncType]
    /// Import section entries in declaration order.
    export imports: HeapList[Import]
    /// Function section type indices for module-defined functions.
    export func_type_indices: HeapList[u32]
    /// Table section definitions (defined tables only, excluding imported tables).
    export tables: HeapList[TableType]
    /// Memory section definitions (defined memories only, excluding imported memories).
    export memories: HeapList[MemType]
    /// Global section definitions (defined globals only, excluding imported globals).
    export globals: HeapList[GlobalDef]
    /// Export section entries.
    export exports: HeapList[Export]
    /// Optional start function index.
    export start_func: ?u32
    /// Element section segments.
    export elements: HeapList[ElemSegment]
    /// Optional DataCount section count (required when `memory.init` or `data.drop` appear).
    export data_count: ?u32
    /// Data section segments.
    export data_segments: HeapList[DataSegment]
    /// Custom sections in appearance order.
    export custom_sections: HeapList[CustomSection]
    /// Code section bodies (1-to-1 with `func_type_indices`).
    export codes: HeapList[FuncBody]
    /// Number of imported functions.
    export num_imported_funcs: u32
    /// Number of imported tables.
    export num_imported_tables: u32
    /// Number of imported memories.
    export num_imported_memories: u32
    /// Number of imported globals.
    export num_imported_globals: u32
    /// O(1) lookup table of type indices for imported functions (`0..num_imported_funcs`).
    export imported_func_types: HeapList[u32]
    /// O(1) lookup table of types for imported tables (`0..num_imported_tables`).
    export imported_tables: HeapList[TableType]
    /// O(1) lookup table of types for imported memories (`0..num_imported_memories`).
    export imported_memories: HeapList[MemType]
    /// O(1) lookup table of types for imported globals (`0..num_imported_globals`).
    export imported_globals: HeapList[GlobalType]
    // Backing array enabling zero-allocation single-type slices in `BlockSig`.
    single_val_types: [7]ValType
}

impl Free for WasmModule {
    Free(self, a: &Alloc) {
        WasmModule(
            types,
            imports,
            func_type_indices,
            tables,
            memories,
            globals,
            exports,
            start_func: _,
            elements,
            data_count: _,
            data_segments,
            custom_sections,
            codes,
            num_imported_funcs: _,
            num_imported_tables: _,
            num_imported_memories: _,
            num_imported_globals: _,
            imported_func_types,
            imported_tables,
            imported_memories,
            imported_globals,
            single_val_types: _,
        ) := self
        types.Free(a)
        imports.Free(a)
        func_type_indices.Free(a)
        tables.Free(a)
        memories.Free(a)
        globals.Free(a)
        exports.Free(a)
        elements.Free(a)
        data_segments.Free(a)
        custom_sections.Free(a)
        codes.Free(a)
        imported_func_types.Free(a)
        imported_tables.Free(a)
        imported_memories.Free(a)
        imported_globals.Free(a)
    }
}

/// Creates an empty `WasmModule` backed by allocator `alloc`.
export WasmModule.New(alloc: &Alloc): WasmModule from alloc {
    return WasmModule(
        types: HeapList[FuncType].New(alloc),
        imports: HeapList[Import].New(alloc),
        func_type_indices: HeapList[u32].New(alloc),
        tables: HeapList[TableType].New(alloc),
        memories: HeapList[MemType].New(alloc),
        globals: HeapList[GlobalDef].New(alloc),
        exports: HeapList[Export].New(alloc),
        start_func: none,
        elements: HeapList[ElemSegment].New(alloc),
        data_count: none,
        data_segments: HeapList[DataSegment].New(alloc),
        custom_sections: HeapList[CustomSection].New(alloc),
        codes: HeapList[FuncBody].New(alloc),
        num_imported_funcs: 0,
        num_imported_tables: 0,
        num_imported_memories: 0,
        num_imported_globals: 0,
        imported_func_types: HeapList[u32].New(alloc),
        imported_tables: HeapList[TableType].New(alloc),
        imported_memories: HeapList[MemType].New(alloc),
        imported_globals: HeapList[GlobalType].New(alloc),
        single_val_types: SingleValTypes,
    )
}

/// Returns total number of functions (imported + defined) in the module.
export WasmModule.TotalFuncs(&self): u32 {
    return self.num_imported_funcs +% Trunc[u32](self.func_type_indices.Len())
}

/// Returns total number of tables (imported + defined) in the module.
export WasmModule.TotalTables(&self): u32 {
    return self.num_imported_tables +% Trunc[u32](self.tables.Len())
}

/// Returns total number of memories (imported + defined) in the module.
export WasmModule.TotalMemories(&self): u32 {
    return self.num_imported_memories +% Trunc[u32](self.memories.Len())
}

/// Returns total number of globals (imported + defined) in the module.
export WasmModule.TotalGlobals(&self): u32 {
    return self.num_imported_globals +% Trunc[u32](self.globals.Len())
}

/// Returns the Type-section index for function `func_idx` (imported or defined), or `none` if out of bounds.
export WasmModule.FuncTypeIdxOf(&self, func_idx: u32): ?u32 {
    if func_idx < self.num_imported_funcs {
        i := Cast[int](func_idx)
        if i < self.imported_func_types.Len() {
            return some(self.imported_func_types[i])
        }
        return none
    }
    def_idx := Cast[int](func_idx - self.num_imported_funcs)
    if def_idx < self.func_type_indices.Len() {
        return some(self.func_type_indices[def_idx])
    }
    return none
}

/// Returns a shared reference to the `FuncType` of function `func_idx`, or `none` if out of bounds.
export WasmModule.FuncTypeOf(&self, func_idx: u32): ?&FuncType from self {
    type_idx := self.FuncTypeIdxOf(func_idx) else {
        return none
    }
    ti := Cast[int](type_idx)
    if ti < self.types.Len() {
        return some(&self.types[ti])
    }
    return none
}

/// Returns the `TableType` of table `table_idx` (imported or defined), or `none` if out of bounds.
export WasmModule.TableTypeOf(&self, table_idx: u32): ?TableType {
    if table_idx < self.num_imported_tables {
        i := Cast[int](table_idx)
        if i < self.imported_tables.Len() {
            return some(self.imported_tables[i])
        }
        return none
    }
    def_idx := Cast[int](table_idx - self.num_imported_tables)
    if def_idx < self.tables.Len() {
        return some(self.tables[def_idx])
    }
    return none
}

/// Returns the `MemType` of memory `mem_idx` (imported or defined), or `none` if out of bounds.
export WasmModule.MemTypeOf(&self, mem_idx: u32): ?MemType {
    if mem_idx < self.num_imported_memories {
        i := Cast[int](mem_idx)
        if i < self.imported_memories.Len() {
            return some(self.imported_memories[i])
        }
        return none
    }
    def_idx := Cast[int](mem_idx - self.num_imported_memories)
    if def_idx < self.memories.Len() {
        return some(self.memories[def_idx])
    }
    return none
}

/// Returns the `GlobalType` of global `global_idx` (imported or defined), or `none` if out of bounds.
export WasmModule.GlobalTypeOf(&self, global_idx: u32): ?GlobalType {
    if global_idx < self.num_imported_globals {
        i := Cast[int](global_idx)
        if i < self.imported_globals.Len() {
            return some(self.imported_globals[i])
        }
        return none
    }
    def_idx := Cast[int](global_idx - self.num_imported_globals)
    if def_idx < self.globals.Len() {
        return some(self.globals[def_idx].global_type)
    }
    return none
}

/// Resolves a `BlockType` to its `(params, results)` slices borrowing from `self` with zero allocations.
export WasmModule.BlockSig(&self, bt: BlockType): ?(params: []ValType, results: []ValType) from self {
    return match bt {
        .Empty { some((params: self.single_val_types[0..0], results: self.single_val_types[0..0])) }
        .Val(val_type) {
            s := ValTypeSlot(val_type)
            some((params: self.single_val_types[0..0], results: self.single_val_types[s..s + 1]))
        }
        .TypeIdx(idx) {
            ti := Cast[int](idx)
            if ti >= self.types.Len() {
                none
            } else {
                ft := &self.types[ti]
                some((params: ft.params.Items(), results: ft.results.Items()))
            }
        }
    }
}
