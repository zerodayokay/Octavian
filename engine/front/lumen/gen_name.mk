// Why: identifier loads, stores, and typeof/delete must map each lexical resolution kind to the right
// register, cell, capture, dynenv, module, or global opcode.
//
// What: MsgConstAssign, MsgDeleteSuper, MsgYieldStarNoThrow, MessageCount, and FnGen name-resolution,
// TDZ-check, and capture-safety helpers.
//
// How: resolves AST identifiers via Prism's scope tables, emits checked cell/register loads when a
// binding has a TDZ or was not yet initialized, and enforces write-before-capture invariants.

import prism
import std.build
import spectrum.ops

/// The message id of ThrowConstAssign's TypeError: an assignment to a `const` binding.
export const MsgConstAssign: u32 = 0
/// The message id of ThrowReferenceError for `delete super.x` / `delete super[k]` (ECMA-262 13.5.1.2).
export const MsgDeleteSuper: u32 = 1
/// The message id of ThrowTypeError for `yield*` receiving `.throw()` when inner iterator has no `.throw` method.
export const MsgYieldStarNoThrow: u32 = 2
/// Total number of generator-emitted Throw* message ids (for `verify.Limits.messages`).
export const MessageCount: u32 = 4

// Where a name lives at a use site.
enum PlaceKind {
    // A frame register.
    Reg
    // A cell held in a frame register (LdLocalCell, StLocalCell).
    LocalCell
    // A value captured by the running closure (LdCapture).
    CapValue
    // A cell captured by the running closure (LdCell, StCell and their checked forms).
    CapCell
    // A global, through the global IC (GetGlobal, SetGlobal).
    Global
    // A name looked up through the `dynenv` chain (LdName, StName).
    Dynamic
    // A live ES module binding (LdModuleVar, StModuleVar).
    ModuleVar
    // An imported binding resolved through the running agent's import-cell table.
    ImportCell
}

// A resolved name: its place, register or capture index, atom, local declaration (or -1),
// whether a use must check the TDZ, whether it is immutable, and whether a write to it does
// nothing (a sloppy write to a named function expression's own name, 15.2.5 step 3).
struct Place {
    kind: PlaceKind
    index: u32
    atom: u32
    decl: i32
    tdz: bool
    is_const: bool
    silent: bool
}

// Resolves the identifier reference at node `node` through Prism's resolution.
FnGen.PlaceOfRef(mut self, node: u32): GenError!Place {
    n := self.br.nodes[int(node)]
    r := self.bs.ResolutionOf(node) else {
        fail GenInternal(pos: n.pos)
    }
    unbound := r.kind == prism.ResolutionKind.Global || r.kind == prism.ResolutionKind.Dynamic
    if unbound && r.name_atom == self.atoms.arguments && r.name_atom != prism.NoAtom {
        if p := self.ArgumentsPlace(r.kind == prism.ResolutionKind.Dynamic) {
            return p
        }
    }
    var p := try self.ResolvedPlace(r, n.pos)
    if r.is_fn_name {
        // InitFunctionName loaded it with LdCallee. SetMutableBinding on funcEnv's non-strict immutable binding (9.1.1.1.5 step 4): a TypeError only
        // in strict code.
        p.is_const = true
        p.silent = !self.br.strict
    }
    return p
}

// Looks up `atom` in `self.import_map` and allocates/dedups its `ImportCell` capture slot.
FnGen.EnsureImportCapture(mut self, atom: u32, pos: u32): GenError!u32 {
    for ent in self.import_map {
        if ent.local_atom == atom {
            for k in 0..self.import_caps.Len() {
                ic := self.import_caps.Items()[k]
                if ic.module_id == ent.module_id && ic.export_index == ent.export_index {
                    return Trunc[u32](self.lay.caps.Len() + k)
                }
            }
            cidx := try self.cb.consts.AddImportCell(ent.module_id, ent.export_index, self.map.Of(atom))
            slot := Trunc[u32](self.lay.caps.Len() + self.import_caps.Len())
            try self.import_caps.Push(ImportCapEntry(
                module_id: ent.module_id,
                export_index: ent.export_index,
                name_atom: atom,
                const_idx: cidx,
            ))
            return slot
        }
    }
    fail IsolatedRejected(pos: pos)
}

// Resolves a Prism `ModuleBinding` slot index through the unit's dense ModulePlan.
FnGen.ModulePlace(&self, prism_slot: u32, atom: u32, decl: i32, tdz: bool, is_const: bool, pos: u32): GenInternal!Place {
    mp := self.mod_plan else {
        fail GenInternal(pos: pos)
    }
    slot := try mp.SlotOf(prism_slot, pos)
    return Place(kind: PlaceKind.ModuleVar, index: slot, atom: atom, decl: decl, tdz: tdz, is_const: is_const, silent: false)
}

// The place Prism's resolution `r` names.
FnGen.ResolvedPlace(mut self, r: prism.NameResolution, pos: u32): GenError!Place {
    in_eval := self.unit.bodies.Len() > 0 && self.unit.bodies[0].kind == prism.FunctionKind.Eval
    if in_eval && self.lay.dynenv_reg != NoReg {
        if r.kind == prism.ResolutionKind.Global {
            return Place(kind: PlaceKind.Dynamic, index: 0, atom: r.name_atom, decl: -1, tdz: false, is_const: false, silent: false)
        }
        if !self.unit.bodies[0].strict && r.decl_body_id == 0 && (r.decl_kind == prism.DeclKind.Var || r.decl_kind == prism.DeclKind.Function) {
            return Place(kind: PlaceKind.Dynamic, index: 0, atom: r.name_atom, decl: -1, tdz: false, is_const: false, silent: false)
        }
    }
    return match r.kind {
        .Register { try self.LocalPlace(self.lay.reg_decl, r.slot_index, r, pos) }
        .CapturedValue { Place(kind: PlaceKind.CapValue, index: r.slot_index, atom: r.name_atom, decl: -1, tdz: false, is_const: r.is_const, silent: false) }
        .Cell {
            if r.is_local {
                try self.LocalPlace(self.lay.cell_decl, r.slot_index, r, pos)
            } else if self.isolated && r.decl_body_id >= 0 && int(r.decl_body_id) < self.in_subtree.Len() && !self.in_subtree[int(r.decl_body_id)] {
                Place(kind: PlaceKind.CapValue, index: r.slot_index, atom: r.name_atom, decl: -1, tdz: false, is_const: true, silent: false)
            } else {
                Place(kind: PlaceKind.CapCell, index: r.slot_index, atom: r.name_atom, decl: -1, tdz: r.needs_tdz, is_const: r.is_const, silent: false)
            }
        }
        .Global { Place(kind: PlaceKind.Global, index: 0, atom: r.name_atom, decl: -1, tdz: false, is_const: false, silent: false) }
        .Dynamic { Place(kind: PlaceKind.Dynamic, index: 0, atom: r.name_atom, decl: -1, tdz: false, is_const: false, silent: false) }
        .ModuleBinding {
            if self.isolated && r.decl_kind == prism.DeclKind.Import {
                cap_idx := try self.EnsureImportCapture(r.name_atom, pos)
                Place(kind: PlaceKind.ImportCell, index: cap_idx, atom: r.name_atom, decl: -1, tdz: true, is_const: true, silent: false)
            } else {
                is_const := r.is_const || r.decl_kind == prism.DeclKind.Import
                try self.ModulePlace(r.slot_index, r.name_atom, -1, r.needs_tdz || r.decl_kind == prism.DeclKind.Import, is_const, pos)
            }
        }
    }
}

// A local register or cell binding named by Prism's ordinal `ord` in `table`.
FnGen.LocalPlace(&self, table: []u32, ord: u32, r: prism.NameResolution, pos: u32): GenInternal!Place {
    if int(ord) >= table.Len() || table[int(ord)] == NoReg {
        fail GenInternal(pos: pos)
    }
    d := int(table[int(ord)])
    reg := self.lay.decl_reg[d]
    if reg == NoReg {
        fail GenInternal(pos: pos)
    }
    kind := if self.bs.decls[d].storage == prism.BindingStorage.Cell { PlaceKind.LocalCell } else { PlaceKind.Reg }
    return Place(kind: kind, index: reg, atom: r.name_atom, decl: Trunc[i32](d), tdz: r.needs_tdz, is_const: r.is_const, silent: false)
}

// The `arguments` binding (ECMA-262 10.2.11 step 22): this function's object, or the one an arrow
// captures. In sloppy code with a `dynenv` chain (`dynamic`) a `with` object can shadow it
// (9.1.1.2.1), so a use inside a `with` of this body, or in an arrow, resolves through the chain,
// which holds the binding as a cell (args_cell), and gets none here; a function's other uses are
// that cell. Strict code has no `with` between a use and its function: the binding is local.
FnGen.ArgumentsPlace(&self, dynamic: bool): ?Place {
    if dynamic && !self.br.strict {
        if self.br.kind.IsArrow() || self.InsideWith() || self.lay.args_cell == NoReg {
            return none
        }
        return some(Place(kind: PlaceKind.LocalCell, index: self.lay.args_cell, atom: self.atoms.arguments, decl: -1, tdz: false, is_const: false, silent: false))
    }
    if !self.br.kind.IsArrow() && self.lay.args_cell != NoReg {
        return some(Place(kind: PlaceKind.LocalCell, index: self.lay.args_cell, atom: self.atoms.arguments, decl: -1, tdz: false, is_const: false, silent: false))
    }
    if self.lay.args_reg != NoReg {
        return some(Place(kind: PlaceKind.Reg, index: self.lay.args_reg, atom: self.atoms.arguments, decl: -1, tdz: false, is_const: false, silent: false))
    }
    if self.lay.args_cap != NoCap {
        cap_idx := Trunc[u32](self.lay.args_cap)
        is_cell := int(cap_idx) < self.lay.caps.Len() && self.lay.caps[int(cap_idx)].kind == CaptureKind.Cell
        kind := if is_cell { PlaceKind.CapCell } else { PlaceKind.CapValue }
        return some(Place(kind: kind, index: cap_idx, atom: self.atoms.arguments, decl: -1, tdz: false, is_const: false, silent: false))
    }
    return none
}

// Whether a `with` scope of this body encloses the node being generated.
FnGen.InsideWith(&self): bool {
    var s := Trunc[i32](self.cur_scope)
    for s >= 0 {
        sc := &self.bs.scopes[int(s)]
        if sc.kind == prism.ScopeKind.With {
            return true
        }
        s = sc.parent_scope_id
    }
    return false
}

// The place of a declared name with no resolution of its own (a `var` declarator, a `for-in`
// head): the declaration seen from the current scope (ResolveBinding), through `dynenv` when a
// `with` scope lies between, or the global.
FnGen.PlaceOfDecl(mut self, atom: u32, pos: u32): GenError!Place {
    var s := Trunc[i32](self.cur_scope)
    var crossed := false
    for s >= 0 {
        su := int(s)
        if d := self.DeclIn(Trunc[u32](su), atom) {
            if crossed {
                break
            }
            return try self.PlaceOfLocalDecl(d, pos)
        }
        sc := &self.bs.scopes[su]
        if sc.kind == prism.ScopeKind.With {
            crossed = true
        }
        s = sc.parent_scope_id
    }
    kind := if self.lay.dynenv_reg != NoReg { PlaceKind.Dynamic } else { PlaceKind.Global }
    return Place(kind: kind, index: 0, atom: atom, decl: -1, tdz: false, is_const: false, silent: false)
}

// The place of local declaration `d`.
FnGen.PlaceOfLocalDecl(&self, d: int, pos: u32): GenInternal!Place {
    dec := &self.bs.decls[d]
    if self.br.kind == prism.FunctionKind.Eval && !self.br.strict && dec.scope_id == 0 && (dec.kind == prism.DeclKind.Var || dec.kind == prism.DeclKind.Function) {
        return Place(kind: PlaceKind.Dynamic, index: 0, atom: dec.name_atom, decl: -1, tdz: false, is_const: false, silent: false)
    }
    is_const := dec.kind == prism.DeclKind.Const || dec.kind == prism.DeclKind.Using || dec.kind == prism.DeclKind.AwaitUsing || dec.kind == prism.DeclKind.Import
    return match dec.storage {
        .Global { Place(kind: PlaceKind.Global, index: 0, atom: dec.name_atom, decl: Trunc[i32](d), tdz: false, is_const: is_const, silent: false) }
        .ModuleBinding { try self.ModulePlace(dec.slot_index, dec.name_atom, Trunc[i32](d), dec.has_tdz || dec.kind == prism.DeclKind.Import, is_const, pos) }
        _ {
            reg := self.lay.decl_reg[d]
            if reg == NoReg {
                fail GenInternal(pos: pos)
            }
            kind := if dec.storage == prism.BindingStorage.Cell { PlaceKind.LocalCell } else { PlaceKind.Reg }
            Place(kind: kind, index: reg, atom: dec.name_atom, decl: Trunc[i32](d), tdz: dec.has_tdz, is_const: is_const, silent: false)
        }
    }
}

// The declaration of `atom` in scope `sid` itself.
FnGen.DeclIn(&self, sid: u32, atom: u32): ?int {
    k := DeclKey(sid, atom)
    d := self.lay.decl_index.Get(&k) else {
        return none
    }
    return some(int(*d))
}

// `p` once a Load of it has run in the same expression: a register binding that passed its
// CheckTdz cannot be back in its TDZ when the expression stores to it (no scope is entered in
// between), so the store checks nothing again. A cell keeps its checked store.
Place.AfterRead(&self): Place {
    var q := *self
    if q.kind == PlaceKind.Reg {
        q.tdz = false
    }
    return q
}

// Whether a use of `p` must check its TDZ: a TDZ binding whose declaration is not known to have
// run on every path here.
FnGen.NeedsCheck(&self, p: &Place): bool {
    return p.tdz && (p.decl < 0 || !self.inited[int(p.decl)])
}

// Reads `p`; a register binding is used in place, every other place is loaded into `dst` or a
// fresh temporary (GetValue, ECMA-262 6.2.5.5).
FnGen.Load(mut self, p: &Place, dst: ?u32): GenError!Val {
    if p.kind == PlaceKind.Reg {
        if self.NeedsCheck(p) {
            try self.CheckTdz(p)
        }
        if d := dst {
            try self.Move(d, p.index)
            return Val(reg: d, temp: false)
        }
        return Val(reg: p.index, temp: false)
    }
    var v := Val(reg: 0, temp: false)
    if d := dst {
        v = Val(reg: d, temp: false)
    } else {
        v = Val(reg: try self.Temp(), temp: true)
    }
    try self.LoadInto(p, v.reg)
    return v
}

// Loads a non-register place into `dst`.
FnGen.LoadInto(mut self, p: &Place, dst: u32): GenError!void {
    match p.kind {
        .Reg { try self.Move(dst, p.index) }
        .LocalCell {
            // A TDZ-capable cell always takes the checked load (LV14); others never need it.
            op := if self.TdzCapable(p) { ops.Op.LdLocalCellChecked } else { ops.Op.LdLocalCell }
            try self.E2(op, OpReg(dst), OpReg(p.index))
        }
        .CapValue { try self.E2(ops.Op.LdCapture, OpReg(dst), OpCapture(p.index)) }
        .CapCell {
            op := if self.TdzCapable(p) { ops.Op.LdCellChecked } else { ops.Op.LdCell }
            try self.E2(op, OpReg(dst), OpCapture(p.index))
        }
        .Global {
            // The global `undefined` is non-writable and non-configurable (ECMA-262 19.1.4), and a
            // script cannot shadow it with a lexical declaration (16.1.7 step 4.b).
            if p.atom == self.atoms.undefined {
                try self.E1(ops.Op.LdUndef, OpReg(dst))
                return
            }
            try self.S2(ops.Op.GetGlobal, OpReg(dst), try self.AtomK(p.atom))
        }
        .Dynamic {
            try self.S3(ops.Op.LdName, OpReg(dst), OpReg(self.lay.dynenv_reg), try self.AtomK(p.atom))
        }
        .ModuleVar {
            try self.E2(ops.Op.LdModuleVar, OpReg(dst), OpIndex(p.index))
        }
        .ImportCell {
            try self.E2(ops.Op.LdCellChecked, OpReg(dst), OpCapture(p.index))
        }
    }
}

// Checks the TDZ register binding `p` (CheckTdz), which then holds no hole for a Move to copy.
FnGen.CheckTdz(mut self, p: &Place): GenError!void {
    try self.E2(ops.Op.CheckTdz, OpReg(p.index), try self.AtomK(p.atom))
    self.tdz_checked = p.index
}

// Whether `p`'s binding can be in its TDZ (`let`, `const`, `class`): the TDZ-capable bit of its `names` entries or
// capture, which the verifier rejects on an unchecked cell load. A register binding's checks are verified by LV14.
FnGen.TdzCapable(&self, p: &Place): bool {
    return match p.kind {
        .LocalCell {
            // The register's: sibling scopes' cells share it (FnLayout.cell_tdz).
            p.index >= self.lay.cell_base && int(p.index - self.lay.cell_base) < self.lay.cell_tdz.Len() && self.lay.cell_tdz[int(p.index - self.lay.cell_base)]
        }
        .CapCell { p.tdz || (int(p.index) < self.lay.cap_tdz.Len() && self.lay.cap_tdz[int(p.index)]) }
        _ { p.tdz }
    }
}

// The TDZ check alone of a cell binding `p` whose declaration may not have run: a checked load into a scratch
// register, which throws the ReferenceError (PutValue on an uninitialized binding, ECMA-262 9.1.1.1.5 step 3, before
// an immutable binding's TypeError, step 4).
FnGen.CheckCellTdz(mut self, p: &Place): GenError!void {
    if !self.NeedsCheck(p) || (p.kind != PlaceKind.LocalCell && p.kind != PlaceKind.CapCell) {
        return
    }
    t := try self.Temp()
    try self.LoadInto(p, t)
    self.Free(t)
}

// Assigns `v` to `p` (PutValue, ECMA-262 6.2.5.6): the TDZ check first, then the `const` check,
// then the store.
FnGen.Store(mut self, p: &Place, v: u32): GenError!void {
    if p.kind == PlaceKind.Reg && self.NeedsCheck(p) {
        try self.CheckTdz(p)
    }
    if p.silent {
        return
    }
    if p.is_const {
        try self.CheckCellTdz(p)
        try self.E1(ops.Op.ThrowConstAssign, OpIndex(MsgConstAssign))
        return
    }
    try self.StoreRaw(p, v, false)
}

// Initializes `p` with `v` at its declaration (InitializeReferencedBinding): no TDZ or `const`
// check; from here on the declaration has run.
FnGen.Init(mut self, p: &Place, v: u32): GenError!void {
    try self.StoreRaw(p, v, true)
    if p.decl >= 0 {
        self.inited[int(p.decl)] = true
        if self.bs.decls[int(p.decl)].scope_id == self.switch_scope {
            try self.case_inits.Push(Trunc[u32](p.decl))
        }
    }
}

// The store itself. A write to a binding a closure captured by value since its last write
// violates the write-before-capture invariant.
FnGen.StoreRaw(mut self, p: &Place, v: u32, init: bool): GenError!void {
    if build.Profile != build.ProfileKind.Release && p.decl >= 0 {
        // INVARIANT WRITE-BEFORE-CAPTURE: no write targets a captured-by-value binding after its first CreateClosure.
        Assert(!self.captured[int(p.decl)])
    }
    match p.kind {
        .Reg { try self.Move(p.index, v) }
        .LocalCell {
            // `v` is an ordinary value, never the hole: StLocalCellChecked checks the cell.
            op := if !init && self.NeedsCheck(p) { ops.Op.StLocalCellChecked } else { ops.Op.StLocalCell }
            try self.E2(op, OpReg(p.index), OpReg(v))
        }
        .CapValue {
            fail GenInternal(pos: self.pos)
        }
        .CapCell {
            // `v` is an ordinary value, never the hole: StCellChecked checks the cell.
            op := if p.tdz && !init { ops.Op.StCellChecked } else { ops.Op.StCell }
            try self.E2(op, OpCapture(p.index), OpReg(v))
        }
        .Global {
            if init && p.decl >= 0 && IsLexicalDecl(self.bs.decls[int(p.decl)].kind) {
                try self.InitGlobalLexical(p, v)
                return
            }
            try self.S2(ops.Op.SetGlobal, try self.AtomK(p.atom), OpReg(v))
        }
        .Dynamic {
            try self.S3(ops.Op.StName, OpReg(self.lay.dynenv_reg), try self.AtomK(p.atom), OpReg(v))
        }
        .ModuleVar {
            try self.E2(ops.Op.StModuleVar, OpReg(v), OpIndex(p.index))
        }
        .ImportCell {
            fail GenInternal(pos: self.pos)
        }
    }
}

// Initializes the script-scope `let` or `const` binding `p`, which DeclareGlobals created in its TDZ,
// to `v` (16.1.7 step 15.b; InitializeReferencedBinding, 9.1.1.1.4): unlike SetGlobal, no TDZ or
// `const` check. The binding is a global name (01 EX8), so later reads and writes go through
// GetGlobal and SetGlobal, which keep the TDZ and `const` checks.
FnGen.InitGlobalLexical(mut self, p: &Place, v: u32): GenError!void {
    try self.E2(ops.Op.InitGlobalLexical, try self.AtomK(p.atom), OpReg(v))
}

// The register a value for `p` may be computed straight into: the binding's own register when
// no check stands between (so `x = a + b` is one `Add`). The caller still calls Store or
// Init with that register, which then moves nothing and preserves the write-before-capture check.
FnGen.DirectTarget(&self, p: &Place): ?u32 {
    if p.kind == PlaceKind.Reg && !p.is_const && !self.NeedsCheck(p) {
        return some(p.index)
    }
    return none
}
