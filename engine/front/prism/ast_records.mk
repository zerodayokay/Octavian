// Why: Defines the immutable per-body AST, module import/export, private-name, and scope-resolution records returned in `ParseUnit`.
// What: `ImportEntry`, `ExportEntry`, `PrivateNameDecl`, `PrivateNameUse`, `ClassPrivateInfo`, `BodyRecord`, `ResolutionKind`, `BindingStorage`, `DeclKind`, `ScopeKind`, `DynEnvKind`, `ArgumentsMode`, `ThisMode`, `ScopeDescriptor`, `CaptureEntry`, `BindingDecl`, `ScopeRecord`, `ScopeOpening`, `NameResolution`, `BodyScope`, and `ParseUnit`.
// How: Every body owns an independent flat node/extra slice in `BodyRecord`; `ParseUnit` borrows `Source` and arena storage and pairs each body with a `BodyScope` lookup table.

/// Module import binding entry recorded during parsing for module validation.
export struct ImportEntry {
    /// Local binding atom id (`NoAtom` for side-effect-only `import "x"`).
    export local_atom: u32
    /// Imported export name (`NoAtom` for namespace `* as ns` or side-effect import).
    export import_atom: u32
    /// True for namespace import `* as ns`.
    export is_namespace: bool
    /// True for `import default`.
    export is_default: bool
    /// Source byte position of the specifier/binding.
    export pos: u32
}

/// Module export entry recorded during parsing for duplicate and undefined export checks.
export struct ExportEntry {
    /// Exported external name atom id (`"default"` for default exports, `NoAtom` for bare `export * from`).
    export export_atom: u32
    /// Local binding name atom id (`NoAtom` if re-export `from "..."` or anonymous `export default expr`).
    export local_atom: u32
    /// True if this export re-exports from another module (`from "..."`).
    export has_from: bool
    /// True if this is `export * from "..."` (without `as`).
    export is_star: bool
    /// True if `export default ...`.
    export is_default: bool
    /// Source byte position.
    export pos: u32
}

/// Private identifier declaration inside a class body.
export struct PrivateNameDecl {
    /// Atom id of the private name (without `#`).
    export name_atom: u32
    /// True if declared with `static`.
    export is_static: bool
    /// True if getter (`get #x`).
    export is_getter: bool
    /// True if setter (`set #x`).
    export is_setter: bool
    /// Source byte position.
    export pos: u32
}

/// A private identifier inherited by direct eval, before interning.
export struct EvalPrivateName {
    /// The identifier without its leading hash.
    export name: str
    /// The lexical function's private capture slot.
    export capture: u32
}

/// An outer private name expressed in the parsed unit's atom space.
export struct EvalPrivateBinding {
    /// The identifier atom in the eval source.
    export atom: u32
    /// The slot in the caller closure containing its private identity.
    export capture: u32
}

/// Private identifier reference inside a class body or nested body.
export struct PrivateNameUse {
    /// Atom id of the private name (without `#`).
    export name_atom: u32
    /// Source byte position.
    export pos: u32
    /// Index into `ParseUnit.classes` of the innermost enclosing class (`-1` if none).
    export class_idx: i32
}

/// Class private-name declaration table (for `AllPrivateIdentifiersValid` and duplicate private name checks).
export struct ClassPrivateInfo {
    /// Class index (`0..`).
    export class_id: u32
    /// Parent class index (`-1` if top-level class).
    export parent_class_id: i32
    /// Owning body id.
    export owner_body_id: u32
    /// Byte range from the class keyword through the closing brace.
    export start_pos: u32
    /// Exclusive end of the class definition in the source text.
    export end_pos: u32
    /// Declared private names in this class.
    export decls: []PrivateNameDecl
}

/// Per-body parsed AST and metadata.
export struct BodyRecord {
    /// Dense body index (`0` = root body).
    export body_id: u32
    /// Parent body index (`-1` for root).
    export parent_body_id: i32
    /// Function/body kind.
    export kind: FunctionKind
    /// Optional function/method name atom (`NoAtom` if anonymous).
    export name_atom: u32
    /// Byte offset of start of function/class-element/script.
    export start_pos: u32
    /// Byte offset immediately after end of function/script.
    export end_pos: u32
    /// Byte offset of opening `{` (or start of concise arrow expression).
    export body_start_pos: u32
    /// Byte offset immediately after closing `}` (or end of concise arrow expression).
    export body_end_pos: u32
    /// Byte offset immediately after formal parameter list `)` (or `0` if none).
    export param_end_pos: u32
    /// Effective strict mode of this body.
    export strict: bool
    /// True iff this body directly had a `"use strict"` directive prologue.
    export has_use_strict: bool
    /// True iff parsed under Module goal.
    export is_module: bool
    /// True iff all formal parameters are simple `BindingIdentifier`s.
    export has_simple_params: bool
    /// True iff formal parameter list had duplicate parameter names.
    export has_dup_params: bool
    /// Byte offset of first duplicate parameter (if `has_dup_params`).
    export dup_param_pos: u32
    /// True iff body or its parameter list had strict-mode parameter errors (`eval`/`arguments`/reserved) found before `"use strict"`.
    export has_strict_param_err: bool
    /// Byte offset of first strict parameter error.
    export strict_param_err_pos: u32
    /// True iff parameter list or function name used a strict-mode error (`eval`/`arguments`/reserved) found before `"use strict"`.
    export strict_fn_name_err: bool
    /// Byte offset of strict function name error.
    export strict_fn_name_err_pos: u32
    /// Declared parameter count (`A`).
    export declared_param_count: u16
    /// `Function.prototype.length` (parameters before first default or rest).
    export length_count: u16
    /// True iff `this` appears in this body.
    export uses_this: bool
    /// True iff `arguments` identifier appears in this body.
    export uses_arguments: bool
    /// True iff `new.target` appears in this body.
    export uses_new_target: bool
    /// True iff `super.prop` / `super[expr]` appears in this body.
    export uses_super_prop: bool
    /// True iff `super(...)` appears in this body.
    export uses_super_call: bool
    /// Direct eval inherits the syntactic context of the enclosing non-arrow.
    export allow_new_target: bool
    /// A method or class initializer permits SuperProperty references.
    export allow_super_prop: bool
    /// A derived constructor permits SuperCall.
    export allow_super_call: bool
    /// Class field initializers and static blocks ban references to arguments.
    export forbids_arguments: bool
    /// True iff a direct `eval(...)` call appears directly in this body.
    export has_direct_eval: bool
    /// True iff a sloppy direct `eval(...)` call appears directly in this body.
    export has_sloppy_direct_eval: bool
    /// True iff a `with` statement appears directly in this body.
    export has_with: bool
    /// True iff this body is a method/constructor needing `[[HomeObject]]`.
    export needs_home_object: bool
    /// Flat AST nodes array for this body (index `0` is `Program` root).
    export nodes: []AstNode
    /// Variable-length `u32` payload array referenced by `AstNode.a`/`b`.
    export extra: []u32
    /// Formal parameters node index (`0` if none).
    export params_node: u32
    /// Module imports (only populated on `Module` root body).
    export imports: []ImportEntry
    /// Module exports (only populated on `Module` root body).
    export exports: []ExportEntry
    /// Private identifier uses inside this body.
    export private_uses: []PrivateNameUse
    /// Enclosing class index (`-1` if not inside a class).
    export enclosing_class_idx: i32
}

/// How an identifier reference resolves.
export enum ResolutionKind {
    /// Local register in the current function frame.
    Register
    /// Immutable outer capture copied into closure at `CreateClosure`.
    CapturedValue
    /// Mutable or eval/with-exposed binding stored in a heap `Cell`.
    Cell
    /// Module import or exported live binding.
    ModuleBinding
    /// Free global lookup (`GetGlobal` / `SetGlobal`).
    Global
    /// Dynamic lookup through `DynEnv` chain (`LdName` / `StName`).
    Dynamic
}

/// Storage kind of a declared binding after scope analysis and closure conversion.
export enum BindingStorage {
    /// Uncaptured local register.
    Register
    /// Captured by value into inner closures.
    CapturedValue
    /// Allocated in a heap cell (`NewCell`).
    Cell
    /// Module environment binding cell.
    ModuleBinding
    /// A Script's top-level declaration: a property cell of the global object (`var`,
    /// function) or of the script scope (`let`, `const`, `class`), reached by name.
    Global
}

/// Declaration kind in `ScopeTree`.
export enum DeclKind {
    /// `var` declaration.
    Var
    /// `let` declaration.
    Let
    /// `const` declaration.
    Const
    /// `using` declaration.
    Using
    /// `await using` declaration.
    AwaitUsing
    /// `class` declaration.
    Class
    /// `function` / `function*` / `async function` declaration.
    Function
    /// Formal parameter.
    Param
    /// `catch (e)` parameter.
    CatchParam
    /// Module `import` binding.
    Import
    /// Private class member `#name` binding.
    PrivateName
    /// A named function expression's own name (ECMA-262 15.2.5 step 3): an immutable binding to the closure itself,
    /// never in a TDZ; a write to it throws a TypeError in strict code and does nothing in sloppy code.
    FunctionName
    /// `shared struct` declaration (Stage 2 shared structs).
    SharedStruct
}

/// Scope kind in a function body.
export enum ScopeKind {
    /// Top-level script global scope.
    Global
    /// Top-level ES module scope.
    Module
    /// Function variable scope.
    Function
    /// Parameter scope (for functions with non-simple parameters / defaults).
    Parameter
    /// Lexical block scope `{ ... }` / `for` header / `switch` case block.
    Block
    /// `catch (param)` lexical scope.
    Catch
    /// `class` lexical scope (for inner class name binding).
    Class
    /// `with (obj)` dynamic scope.
    With
    /// Class `static { ... }` variable/lexical scope.
    StaticBlock
}

/// `DynEnv` record kind.
export enum DynEnvKind {
    /// `with (obj)` environment entry (`PushWith`).
    With
    /// Sloppy direct `eval` variable table (`PushEvalScope`).
    EvalVars
    /// Static cell list + descriptor (`PushStaticScope`).
    Static
}

/// Mode of `arguments` object creation for a function.
export enum ArgumentsMode {
    /// `arguments` is not referenced (or shadowed by parameter/lexical binding).
    None
    /// Sloppy function with simple parameters: aliases parameter cells.
    Mapped
    /// Strict or non-simple parameter function: unmapped copy.
    Unmapped
    /// Arrow function: inherits `arguments` lexically from enclosing non-arrow function.
    Lexical
}

/// Mode of `this` binding for a body.
export enum ThisMode {
    /// Top-level script/module `this`.
    Global
    /// Dynamic `this` (normal function / method / constructor).
    Dynamic
    /// Derived class constructor `this` (stored in a TDZ cell until `super()`).
    DerivedCtorCell
    /// Lexical `this` inherited by arrow functions.
    Lexical
}

/// Single entry inside a `ScopeDescriptor` mapping a binding atom to its cell slot.
export struct ScopeDescEntry {
    /// Binding name atom id.
    export name_atom: u32
    /// Cell slot index in the scope's cell run.
    export cell_index: u32
    /// True iff this binding has TDZ semantics (`let`/`const`/`class`/`using`).
    export has_tdz: bool
    /// True iff this binding is immutable (`const`/`using`/`await using`).
    export is_const: bool
}

/// Runtime descriptor emitted into a function's constant pool for `with` / direct `eval`.
export struct ScopeDescriptor {
    /// Index of the owning `ScopeRecord` inside the body's scope list.
    export scope_id: u32
    /// `DynEnv` entry kind (`With`, `EvalVars`, or `Static`).
    export kind: DynEnvKind
    /// Name-to-cell mappings for `Static` descriptors (empty for `With` / `EvalVars`).
    export entries: []ScopeDescEntry
}

/// Capture descriptor specifying how an inner closure obtains a captured outer binding.
export enum CaptureSourceKind {
    /// Copied from an immediate parent's register (for `CapturedValue`).
    ParentRegister
    /// Copied from an immediate parent's cell slot (for `Cell`).
    ParentCell
    /// Forwarded from an immediate parent's own capture slot.
    ParentCapture
}

/// Capture entry on a function's scope analysis result.
export struct CaptureEntry {
    /// Binding name atom id.
    export name_atom: u32
    /// Source binding id in the declaring body (or `u32::max` for synthetic `this`/`arguments`/`dynenv`).
    export target_decl_id: u32
    /// True iff captured by value (`CapturedValue`); false iff captured as a shared `Cell`.
    export by_value: bool
    /// Where the immediate parent gets this capture from.
    export src_kind: CaptureSourceKind
    /// Slot index in the immediate parent (register, cell, or parent capture index).
    export src_index: u32
    /// True iff this is a synthetic capture (`this`, `arguments`, `new.target`, `dynenv`, or private name).
    export is_synthetic: bool
}

/// Declaration record produced by scope analysis.
export struct BindingDecl {
    /// Dense declaration index within its `BodyScope`.
    export decl_id: u32
    /// Owning scope index within `BodyScope.scopes`.
    export scope_id: u32
    /// Binding name atom id.
    export name_atom: u32
    /// Declaration kind (`Var`, `Let`, `Const`, `Using`, `AwaitUsing`, `Class`, `Function`, `Param`, `CatchParam`, `Import`, `PrivateName`).
    export kind: DeclKind
    /// Final storage classification (`Register`, `CapturedValue`, `Cell`, `ModuleBinding`).
    export storage: BindingStorage
    /// Assigned register / cell / module slot index within the owning body.
    export slot_index: u32
    /// True iff any inner closure captures this binding.
    export is_captured: bool
    /// True iff this binding requires TDZ checks.
    export has_tdz: bool
    /// True iff this binding is visible to a `with` or direct `eval` site (must be a `Cell`).
    export exposed_to_dyn: bool
    /// True iff this binding is a block-level `FunctionDeclaration` hoisted via Annex B.3.2.
    export is_annex_b_hoisted: bool
    /// Linked `Var` declaration id in the variable scope if `is_annex_b_hoisted` (else `0xFFFF_FFFF`).
    export annex_b_var_decl_id: u32
    /// Number of write sites (excluding initial declaration initializer for `let`/`const`/`var`).
    export write_count: u32
    /// True iff declaration had an initializer at its declaration site.
    export has_init: bool
    /// Byte offset of declaration.
    export decl_pos: u32
}

/// Lexical/variable scope record inside a body.
export struct ScopeRecord {
    /// Dense scope index within `BodyScope.scopes`.
    export scope_id: u32
    /// Parent scope index (`-1` for body root scope).
    export parent_scope_id: i32
    /// Scope kind.
    export kind: ScopeKind
    /// True iff this scope encloses or is a `with` body.
    export has_with: bool
    /// True iff this scope encloses or is a direct `eval` site.
    export has_direct_eval: bool
    /// True iff this scope needs a `Static` `ScopeDescriptor` pushed onto `dynenv`.
    export needs_static_desc: bool
    /// Index into `BodyScope.descriptors` (`-1` if none).
    export desc_index: i32
}

/// A scope that a node of the body opens at run time (a body's own scopes open at its entry).
export struct ScopeOpening {
    /// The node, as `ScopeOpener` encodes it.
    export opener: u64
    /// The scope it opens.
    export scope_id: u32
}

// The opener of a body's own scopes (its root scope and the variable scope of a function with
// a non-simple parameter list), which open at its entry and are not in `BodyScope.opened`.
const NoOpener: u64 = 0xFFFF_FFFF_FFFF_FFFF

/// The opener key of the scope `node` opens: `arm` false for a Block, `for`, `switch`, `catch`
/// clause or class node's own scope; true for the scope an `if` arm or a `with` body, the
/// statement `node`, gets around itself (B.3.3), which a Block arm has besides its own.
export ScopeOpener(node: u32, arm: bool): u64 {
    bit: u64 = if arm { 1 } else { 0 }
    return (u64(node) << 1) | bit
}

/// Resolved name-use site inside a body.
export struct NameResolution {
    /// AST node index of the `IdentRef` inside `BodyRecord.nodes`.
    export node_idx: u32
    /// Identifier atom id.
    export name_atom: u32
    /// Resolution kind (`Register`, `CapturedValue`, `Cell`, `ModuleBinding`, `Global`, `Dynamic`).
    export kind: ResolutionKind
    /// Index into declaring `BodyScope.decls` (for `Register`), `BodyScope.captures` (for `CapturedValue`/`Cell` outer),
    /// `BodyScope.decls` (for local `Cell`), or `0` for `Global`/`Dynamic`.
    export slot_index: u32
    /// True iff the resolved target is local to this body (`Register` or local `Cell`).
    export is_local: bool
    /// True iff TDZ check is required on read/write.
    export needs_tdz: bool
    /// True iff the binding is immutable (`const`/`using`/`await using`).
    export is_const: bool
    /// True iff the binding is a named function expression's own name (DeclKind.FunctionName): immutable, but a
    /// sloppy write to it does nothing (15.2.5 step 3's non-strict immutable binding).
    export is_fn_name: bool
    /// Body index that declared the resolved binding, or -1 for an unresolved name.
    export decl_body_id: i32
    /// Declaration kind of the resolved binding (`DeclKind.Var` for `Global`/`Dynamic`).
    export decl_kind: DeclKind
    /// True iff this identifier reference is a write target.
    export is_write: bool
}

/// Complete scope analysis and closure conversion output for one `BodyRecord`.
export struct BodyScope {
    /// Body index matching `BodyRecord.body_id`.
    export body_id: u32
    /// Scopes inside this body (index `0` is body root scope).
    export scopes: []ScopeRecord
    /// Declarations inside this body.
    export decls: []BindingDecl
    /// Resolved identifier references indexed by AST node or sequential list (`node_res` maps `node_idx` -> index in `resolutions`, `-1` if not `IdentRef`).
    export resolutions: []NameResolution
    /// Map from AST node index to index in `resolutions` (`-1` if not an identifier reference).
    export node_to_res: []i32
    /// Captures needed by this body from enclosing functions.
    export captures: []CaptureEntry
    /// `ScopeDescriptor`s emitted for `with` and direct `eval` in this body.
    export descriptors: []ScopeDescriptor
    /// The scopes a node opens, sorted by `opener`, for `ScopeOpenedBy`.
    export opened: []ScopeOpening
    /// `arguments` binding mode.
    export args_mode: ArgumentsMode
    /// `this` binding mode.
    export this_mode: ThisMode
    /// True iff this body uses a `dynenv` register (`with`, sloppy direct `eval`, or nested inside one).
    export uses_dynenv: bool
    /// True iff this body needs an `evalvars` `DynEnv` entry (`PushEvalScope`).
    export needs_eval_vars: bool
    /// True iff this body captures `this` from an outer derived constructor (TDZ cell).
    export captures_derived_this: bool
    /// True iff this body captures `arguments` from an outer non-arrow function.
    export captures_arguments: bool
    /// True iff this body captures `new.target` from an outer function.
    export captures_new_target: bool
    /// True iff this body captures `super` home object from an outer method.
    export captures_super: bool
    /// Number of local `Register` slots allocated.
    export register_count: u32
    /// Number of local `Cell` slots allocated.
    export cell_count: u32
}

/// Complete output of parsing, early-error checking, and scope analysis for a compilation unit.
export view struct ParseUnit {
    /// The bytes indexed by node spans and the line table, including eval whitespace.
    export source_bytes: []u8
    /// Interned identifier/property atoms.
    export atoms: AtomTable
    /// Decoded literal values.
    export lits: LiteralTable
    /// Line table built during lexing.
    export line_table: LineTable
    /// Per-function-body ASTs (index `0` is root Script/Module/Eval body).
    export bodies: []BodyRecord
    /// Class private-name declaration records across the unit.
    export classes: []ClassPrivateInfo
    /// The private environment inherited by direct eval, empty for other goals.
    export eval_privates: []EvalPrivateBinding
    /// Per-function-body scope & closure analysis results (1:1 with `bodies`).
    export scopes: []BodyScope
    /// All diagnostics collected across all phases.
    export diagnostics: []ParseDiagnostic
    /// Canonical early error, if any.
    export canonical_error: ?ParseDiagnostic
    /// Optional serialized `"VXTS"` v1 portable TypeScript type summary.
    export vx_type_summary: []u8
    /// What the parse read through `ParseOptions.vx_type_index` (`VxTypeDeps`); `VxNoTypeDeps` when it read
    /// nothing, had no index, or resolved types through `ParseSourceWithTypeResolver`.
    export vx_type_deps: VxTypeDeps
    /// Opt-in TypeScript annotation, declaration, and type-only import metadata.
    export ts_meta: TsUnitMeta
}

/// The id of the scope that `opener` (`ScopeOpener`) opens, or `none`: a binary search over the
/// body's scopes, so a consumer walking the tree in its own order finds each scope it enters.
export BodyScope.ScopeOpenedBy(&self, opener: u64): ?u32 {
    var lo := 0
    var hi := self.opened.Len()
    for lo < hi {
        mid := lo + (hi - lo) / 2
        key := self.opened[mid].opener
        if key == opener {
            return some(self.opened[mid].scope_id)
        }
        if key < opener {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    return none
}

/// Looks up the `NameResolution` for AST node `node_idx` in `BodyScope`, or `none`.
export BodyScope.ResolutionOf(&self, node_idx: u32): ?NameResolution {
    idx := int(node_idx)
    if idx < 0 || idx >= self.node_to_res.Len() {
        return none
    }
    ri := self.node_to_res[idx]
    if ri < 0 || int(ri) >= self.resolutions.Len() {
        return none
    }
    return some(self.resolutions[int(ri)])
}

/// Statement indices in a parsed body's top-level Program.
export BodyRecord.ProgramItems(&self): []u32 from self {
    span := int(self.nodes[0].a)
    len := int(self.extra[span])
    return self.extra[span + 1..span + 1 + len]
}
