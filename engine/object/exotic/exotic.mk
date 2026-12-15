// Why: the global object unifies configurable global dictionary properties, top-level script lexical bindings, and monomorphic IC fast paths.
// What: GlobalBindingKind, GlobalReadStatus, GlobalReadResult, GlobalWriteStatus, GlobalWriteResult, GlobalObject (New, ShapeId, Prototype, PreventExtensions, FastReadSlot, FastWriteSlot, LookupGlobalSlot, script lexical declarations, GetBinding, SetBinding, DeleteGlobalProperty, Release), and Layer.
// How: pairs a GlobalCellTable for global properties with a second GlobalCellTable for script lexical bindings, checking script_scope first so lexical declarations shadow globals cleanly and guard GlobalCell ICs via scope length.

import cell
import oct_base.hash
import oct_heap.word
import oct_platform.vm
import prop
import protector
import shape

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + prop.Layer() + protector.Layer() + shape.Layer() + cell.Layer()
}

/// Which EX8 global environment table resolved a global binding lookup.
export enum GlobalBindingKind {
    /// Binding does not exist in either `script_scope` or the global property dictionary.
    Missing
    /// Binding lives in `script_scope` (top-level `let`, `const`, `class`), consulted first (EX8).
    ScriptLexical
    /// Binding lives in the global object's named property dictionary (`global_dict`, EX8 / VC7).
    GlobalProperty
}

/// Typed outcome of reading a global binding (EX8, G1: TDZ/errors are values, never panics).
export enum GlobalReadStatus {
    /// Binding exists and is initialized; `value` holds its current word and `cell` holds its VC7 metadata.
    Ok
    /// Binding exists in `script_scope` but is still in the temporal dead zone (`word.Uninitialized`).
    TdzReferenceError
    /// Binding does not exist in either table.
    NotDefined
}

/// Result returned by `GlobalObject.GetBinding`.
export struct GlobalReadResult {
    /// Outcome status (`Ok`, `TdzReferenceError`, or `NotDefined`).
    export status: GlobalReadStatus
    /// Where the binding was found (`ScriptLexical`, `GlobalProperty`, or `Missing`).
    export binding: GlobalBindingKind
    /// Property cell slot index inside that table.
    export slot: u32
    /// Value word (`word.Undefined` when not initialized / not found).
    export val: word.Value
    /// Active VC7 validity cell id (`protector.InvalidCellId` if mutable or missing).
    export validity_cell: u32
}

/// Typed outcome of writing to a global binding via EX8 lookup semantics.
export enum GlobalWriteStatus {
    /// Write succeeded cleanly (possibly invalidating/generalizing the VC7 cell).
    Ok
    /// Binding is in `script_scope` TDZ (`word.Uninitialized` before initialization).
    TdzReferenceError
    /// Binding is immutable (`const` in `script_scope` or non-writable property in `global_dict`).
    ReadOnlyTypeError
    /// Binding was absent in `script_scope` and defined or rejected according to extensibility.
    Missing
}

/// Result returned by `GlobalObject.SetBinding`.
export struct GlobalWriteResult {
    /// Outcome status.
    export status: GlobalWriteStatus
    /// Which scope table was updated.
    export binding: GlobalBindingKind
    /// Slot index inside the target `GlobalCellTable`.
    export slot: u32
    /// Updated VC7 validity cell id after the write.
    export validity_cell: u32
}

/// ECMAScript Global Object combining a global property table and script-level lexical scope.
/// Named properties live in a VC7 `GlobalCellTable` dictionary rather than shape slots so each binding
/// can be folded and guarded individually, its prototype is host-defined, and `script_scope` (`let`/`const`/`class`)
/// is consulted first before `global_dict` as GlobalDeclarationInstantiation requires.
export linear struct GlobalObject {
    obj_shape: u32
    host_proto: u64
    realm_subspace: u16
    owner: u32
    extensible: bool
    global_dict: protector.GlobalCellTable
    script_scope: protector.GlobalCellTable
}

/// Creates a new EX8 `GlobalObject` with host-defined `host_proto` and empty VC7 `global_dict` and `script_scope`.
/// Assigns an `InstanceGlobalObject` root shape carrying `ShapeFlagExoticGet` and zero property slots.
/// An object-valued caller must validate and pin a private prototype before constructing its key and pass its
/// owning agent's shape catalogue, or prove the prototype public.
export GlobalObject.New(
    a: &Arena,
    ss: &shape.ShapeSpace,
    agent: ?&shape.AgentShapes,
    host_proto: u64,
    realm_subspace: u16,
    owner: u32,
    secret: hash.Secret,
): vm.Error!GlobalObject {
    sid := try ss.GetOrCreateRootShape(agent, GlobalRootKey(host_proto, realm_subspace, owner))
    global_dict := try protector.GlobalCellTable.New(a, secret)
    onerr global_dict.Release()
    script_scope := try protector.GlobalCellTable.New(a, secret)
    return GlobalObject(
        obj_shape: sid,
        host_proto: host_proto,
        realm_subspace: realm_subspace,
        owner: owner,
        extensible: true,
        global_dict: global_dict,
        script_scope: script_scope,
    )
}

/// The global object's root key: no inline slots, since its named properties are property cells (EX8), and its one
/// internal word (O9).
GlobalRootKey(proto: u64, realm_subspace: u16, owner: u32): shape.RootShapeKey {
    return shape.MakeRootShapeKey(cell.InstanceGlobalObject, proto, 0, 1, realm_subspace, owner)
}

/// Returns the EX8 global object's shape id (guaranteed to carry `ShapeFlagExoticGet` and `prop_count == 0`).
export GlobalObject.ShapeId(&self): u32 {
    return self.obj_shape
}

/// Returns the host-defined `[[Prototype]]` tag/reference installed on this EX8 global object.
export GlobalObject.Prototype(&self): u64 {
    return self.host_proto
}

/// Updates the host-defined `[[Prototype]]` (transitioning the global object's exotic root shape).
/// Object-valued callers have the same pinning and ownership precondition as `GlobalObject.New`.
export GlobalObject.SetPrototype(
    mut self,
    ss: &shape.ShapeSpace,
    agent: ?&shape.AgentShapes,
    new_proto: u64,
): vm.Error!bool {
    if !self.extensible && new_proto != self.host_proto {
        return false
    }
    shape_owner: u32 = if word.IsObject(new_proto) {
        if ag := agent { ag.Id() } else { self.owner }
    } else {
        self.owner
    }
    shape_agent: ?&shape.AgentShapes = if shape_owner != 0 { agent } else { none }
    self.obj_shape = try ss.GetOrCreateRootShape(shape_agent, GlobalRootKey(new_proto, self.realm_subspace, shape_owner))
    self.host_proto = new_proto
    return true
}

/// Marks the global object non-extensible (keeping named properties in `global_dict`, EX8).
export GlobalObject.PreventExtensions(mut self) {
    self.extensible = false
}

/// Returns true iff new properties can still be added to `global_dict`.
export GlobalObject.IsExtensible(&self): bool {
    return self.extensible
}

/// Trusted-space base address of `global_dict` cell slot 0 (`RealmRecord.dict_base`).
export GlobalObject.DictBaseAddr(&self): u64 {
    return self.global_dict.BaseAddr()
}

/// Trusted-space base address of `script_scope` cell slot 0 (`RealmRecord.scope_base`).
export GlobalObject.ScopeBaseAddr(&self): u64 {
    return self.script_scope.BaseAddr()
}

/// Current slot length of `script_scope` (monotonically non-decreasing; guards `global_dict` ICs against new lexical shadowing).
export GlobalObject.ScriptScopeLen(&self): u32 {
    return self.script_scope.Len()
}

/// Fast-path GlobalCell IC read: bypasses hash table lookup when `slot`, `expected_key`, and (for `global_dict`)
/// `script_scope` length still match and the cell is live & initialized.
export GlobalObject.FastReadSlot(&self, is_scope: bool, slot: u32, expected_key: u32, expected_scope_len: u32): ?word.Value {
    if !is_scope && self.script_scope.Len() != expected_scope_len {
        return none
    }
    if is_scope {
        return self.script_scope.FastReadSlot(slot, expected_key)
    }
    return self.global_dict.FastReadSlot(slot, expected_key)
}

/// Fast-path GlobalCell IC write: bypasses hash lookup, validates writability/liveness/non-shadowing,
/// generalizes VC7 state if needed, and returns `some(GlobalWriteResult)` on hit.
export GlobalObject.FastWriteSlot(
    mut self,
    is_scope: bool,
    slot: u32,
    expected_key: u32,
    expected_scope_len: u32,
    val: word.Value,
    obj_shape: u32,
    assumptions: mut protector.AssumptionTable,
    deps: &protector.DepTable,
    current_epoch: u64,
): ?GlobalWriteResult {
    if !is_scope && self.script_scope.Len() != expected_scope_len {
        return none
    }
    if is_scope {
        w := self.script_scope.FastWriteSlot(slot, expected_key, val, obj_shape, assumptions, deps, current_epoch) else {
            return none
        }
        return some(GlobalWriteResult(
            status: GlobalWriteStatus.Ok,
            binding: GlobalBindingKind.ScriptLexical,
            slot: w.slot,
            validity_cell: w.cell.validity_cell,
        ))
    }
    w := self.global_dict.FastWriteSlot(slot, expected_key, val, obj_shape, assumptions, deps, current_epoch) else {
        return none
    }
    return some(GlobalWriteResult(
        status: GlobalWriteStatus.Ok,
        binding: GlobalBindingKind.GlobalProperty,
        slot: w.slot,
        validity_cell: w.cell.validity_cell,
    ))
}

/// Looks up a live, initialized global binding slot for monomorphic GlobalCell IC attachment.
export GlobalObject.LookupGlobalSlot(&self, key: u32): ?(is_scope: bool, slot: u32, writable: bool, scope_len: u32) {
    sl := self.script_scope.Len()
    if sc := self.script_scope.Lookup(key) {
        if sc.cell.state == protector.GlobalCellState.Uninitialized || sc.cell.deleted {
            return none
        }
        return some((is_scope: true, slot: sc.slot, writable: (sc.cell.attrs & shape.AttrWritable) != 0, scope_len: sl))
    }
    if gd := self.global_dict.Lookup(key) {
        if gd.cell.state == protector.GlobalCellState.Uninitialized || gd.cell.deleted {
            return none
        }
        return some((is_scope: false, slot: gd.slot, writable: (gd.cell.attrs & shape.AttrWritable) != 0, scope_len: sl))
    }
    return none
}

/// The global object's named property cells.
export GlobalObject.Dict(&self): &protector.GlobalCellTable from self {
    return &self.global_dict
}

/// The dictionary's cells for the collector's value rewrites.
export GlobalObject.DictMut(mut self): mut protector.GlobalCellTable from self {
    return mut self.global_dict
}

/// The script's lexical property cells.
export GlobalObject.ScriptScope(&self): &protector.GlobalCellTable from self {
    return &self.script_scope
}

/// The script scope's cells for the collector's value rewrites.
export GlobalObject.ScriptScopeMut(mut self): mut protector.GlobalCellTable from self {
    return mut self.script_scope
}

/// Returns the number of live named properties in `global_dict`.
export GlobalObject.GlobalPropertyCount(&self): u32 {
    return self.global_dict.LiveCount()
}

/// Returns the number of live top-level lexical bindings in `script_scope`.
export GlobalObject.ScriptBindingCount(&self): u32 {
    return self.script_scope.LiveCount()
}

/// The lexical-name checks of ECMA-262 GlobalDeclarationInstantiation step 3 (esid sec-globaldeclarationinstantiation)
/// for one name: false when step 3 would throw a SyntaxError.
/// OCT: step 3.a (`HasVarDeclaration`) relies on the global environment's `[[VarNames]]` tracked by the runtime.
export GlobalObject.CanDeclareLexical(&self, key: u32): bool {
    // 3.b. If HasLexicalDeclaration(name) is true, throw a SyntaxError exception.
    if !self.script_scope.Lookup(key).IsNone() {
        return false
    }
    // 3.c-d. HasRestrictedGlobalProperty(name) (esid sec-hasrestrictedglobalproperty): an own property of the global
    // object that is not configurable restricts the name.
    if g := self.global_dict.Lookup(key) {
        return (g.cell.attrs & shape.AttrConfigurable) != 0
    }
    return true
}

/// Declares a top-level lexical (`let`, `const`, or `class`) binding in `script_scope` starting uninitialized (TDZ, EX8).
/// Returns `false` if blocked by GlobalDeclarationInstantiation conflict rules.
export GlobalObject.DeclareScriptLexical(
    mut self,
    key: u32,
    is_const: bool,
    assumptions: mut protector.AssumptionTable,
): vm.Error!bool {
    if !self.CanDeclareLexical(key) {
        return false
    }
    attrs := if is_const { shape.AttrEnumerable } else { shape.AttrWritable | shape.AttrEnumerable }
    _ = try self.script_scope.Define(key, word.Uninitialized, attrs, 0, assumptions)
    return true
}

/// Initializes a declared `script_scope` lexical binding, transitioning TDZ to Constant and returning its root slot.
export GlobalObject.InitializeScriptLexical(
    mut self,
    key: u32,
    val: word.Value,
    obj_shape: u32,
    assumptions: mut protector.AssumptionTable,
    deps: &protector.DepTable,
    current_epoch: u64,
): vm.Error!?u32 {
    cur := self.script_scope.Lookup(key) else {
        return none
    }
    if cur.cell.state != protector.GlobalCellState.Uninitialized {
        return none
    }
    _ = try self.script_scope.WriteSlot(cur.slot, val, obj_shape, assumptions, deps, current_epoch)
    return some(cur.slot)
}

/// Defines or redefines named global property `key` as a VC7 property cell, never a shape slot (EX8). The define has
/// been validated by `[[DefineOwnProperty]]`'s runtime (PR3), so a redefinition replaces the cell's attributes and
/// value; a new property needs an extensible global object (none otherwise).
/// OCT: the store does not refuse a redefinition of a non-configurable property; ValidateAndApplyPropertyDescriptor
/// (esid sec-validateandapplypropertydescriptor) is PR3's single definition, which calls this only for an allowed change.
export GlobalObject.DefineGlobalProperty(
    mut self,
    key: u32,
    val: word.Value,
    attrs: u8,
    obj_shape: u32,
    assumptions: mut protector.AssumptionTable,
    deps: &protector.DepTable,
    current_epoch: u64,
): vm.Error!?protector.GlobalCellLookup {
    if !self.global_dict.Lookup(key).IsNone() {
        return some(try self.global_dict.Redefine(key, val, attrs, obj_shape, assumptions, deps, current_epoch))
    }
    if !self.extensible {
        return none
    }
    return some(try self.global_dict.Define(key, val, attrs, obj_shape, assumptions))
}

/// Looks up a global binding by `key`, consulting `script_scope` (`let`/`const`/`class`) FIRST before `global_dict` (EX8).
export GlobalObject.GetBinding(&self, key: u32): GlobalReadResult {
    // EX8 / GlobalDeclarationInstantiation: script_scope shadows global_dict on lookup.
    if lex := self.script_scope.Lookup(key) {
        if lex.cell.state == protector.GlobalCellState.Uninitialized {
            return GlobalReadResult(
                status: GlobalReadStatus.TdzReferenceError,
                binding: GlobalBindingKind.ScriptLexical,
                slot: lex.slot,
                val: word.Undefined,
                validity_cell: lex.cell.validity_cell,
            )
        }
        return GlobalReadResult(
            status: GlobalReadStatus.Ok,
            binding: GlobalBindingKind.ScriptLexical,
            slot: lex.slot,
            val: lex.cell.val,
            validity_cell: lex.cell.validity_cell,
        )
    }
    if g := self.global_dict.Lookup(key) {
        return GlobalReadResult(
            status: GlobalReadStatus.Ok,
            binding: GlobalBindingKind.GlobalProperty,
            slot: g.slot,
            val: g.cell.val,
            validity_cell: g.cell.validity_cell,
        )
    }
    return GlobalReadResult(
        status: GlobalReadStatus.NotDefined,
        binding: GlobalBindingKind.Missing,
        slot: 0,
        val: word.Undefined,
        validity_cell: protector.InvalidCellId,
    )
}

/// Assigns `val` to a global binding by `key`, consulting `script_scope` first before `global_dict` (EX8, VC7).
/// Enforces TDZ checks, `const` immutability, non-writable global attributes, and creates a new global property cell
/// on extensible objects if absent from both scopes (sloppy implicit global write).
export GlobalObject.SetBinding(
    mut self,
    key: u32,
    val: word.Value,
    obj_shape: u32,
    create_if_missing: bool,
    assumptions: mut protector.AssumptionTable,
    deps: &protector.DepTable,
    current_epoch: u64,
): vm.Error!GlobalWriteResult {
    if lex := self.script_scope.Lookup(key) {
        if lex.cell.state == protector.GlobalCellState.Uninitialized {
            return GlobalWriteResult(
                status: GlobalWriteStatus.TdzReferenceError,
                binding: GlobalBindingKind.ScriptLexical,
                slot: lex.slot,
                validity_cell: lex.cell.validity_cell,
            )
        }
        if (lex.cell.attrs & shape.AttrWritable) == 0 {
            return GlobalWriteResult(
                status: GlobalWriteStatus.ReadOnlyTypeError,
                binding: GlobalBindingKind.ScriptLexical,
                slot: lex.slot,
                validity_cell: lex.cell.validity_cell,
            )
        }
        upd := try self.script_scope.WriteSlot(lex.slot, val, obj_shape, assumptions, deps, current_epoch)
        return GlobalWriteResult(
            status: GlobalWriteStatus.Ok,
            binding: GlobalBindingKind.ScriptLexical,
            slot: upd.slot,
            validity_cell: upd.cell.validity_cell,
        )
    }

    if g := self.global_dict.Lookup(key) {
        if (g.cell.attrs & shape.AttrWritable) == 0 {
            return GlobalWriteResult(
                status: GlobalWriteStatus.ReadOnlyTypeError,
                binding: GlobalBindingKind.GlobalProperty,
                slot: g.slot,
                validity_cell: g.cell.validity_cell,
            )
        }
        upd := try self.global_dict.WriteSlot(g.slot, val, obj_shape, assumptions, deps, current_epoch)
        return GlobalWriteResult(
            status: GlobalWriteStatus.Ok,
            binding: GlobalBindingKind.GlobalProperty,
            slot: upd.slot,
            validity_cell: upd.cell.validity_cell,
        )
    }

    if create_if_missing && self.extensible {
        created := try self.global_dict.Define(key, val, shape.AttrDefaultData, obj_shape, assumptions)
        return GlobalWriteResult(
            status: GlobalWriteStatus.Ok,
            binding: GlobalBindingKind.GlobalProperty,
            slot: created.slot,
            validity_cell: created.cell.validity_cell,
        )
    }

    return GlobalWriteResult(
        status: GlobalWriteStatus.Missing,
        binding: GlobalBindingKind.Missing,
        slot: 0,
        validity_cell: protector.InvalidCellId,
    )
}

/// Deletes a configurable named property from `global_dict` (returning false if missing or non-configurable).
/// Script-scope bindings (`let`/`const`/`class`) are never deletable by `delete`.
export GlobalObject.DeleteGlobalProperty(
    mut self,
    key: u32,
    assumptions: mut protector.AssumptionTable,
    deps: &protector.DepTable,
    current_epoch: u64,
): bool {
    return self.global_dict.Delete(key, assumptions, deps, current_epoch)
}

/// Direct lookup in `global_dict` by key (used when accessing properties on `globalThis` directly rather than lexical lookup).
export GlobalObject.GetGlobalPropertyCell(&self, key: u32): ?protector.GlobalCellLookup {
    return self.global_dict.Lookup(key)
}

/// Direct slot read of a `global_dict` VC7 cell.
export GlobalObject.ReadGlobalCellAt(&self, slot: u32): ?protector.GlobalPropertyCell {
    return self.global_dict.ReadAt(slot)
}

/// Direct slot read of a `script_scope` VC7 cell.
export GlobalObject.ReadScriptCellAt(&self, slot: u32): ?protector.GlobalPropertyCell {
    return self.script_scope.ReadAt(slot)
}

/// Releases the linear `GlobalObject` and its VC7 property-cell tables.
export GlobalObject.Release(self) {
    GlobalObject(
        obj_shape,
        host_proto,
        realm_subspace,
        owner,
        extensible,
        global_dict,
        script_scope,
    ) := self
    _ = obj_shape
    _ = host_proto
    _ = realm_subspace
    _ = owner
    _ = extensible
    global_dict.Release()
    script_scope.Release()
}
