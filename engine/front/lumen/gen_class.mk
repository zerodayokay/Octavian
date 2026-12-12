// Why: ECMAScript classes require coordinated layout of constructors, inheritance, super references,
// private brands/slots, fields, and static blocks.
//
// What: ClassElemStatic, ClassElemPrivate, ClassElemComputed, ClassElemGetter, ClassElemSetter,
// ClassElemField, ClassElemHasInit, and FnGen class planning/emission helpers.
//
// How: pre-plans private slot layouts and captured private environments, evaluates computed keys and
// heritage before class creation, and compiles field initializers and static blocks into child
// functions.

import prism
import spectrum.ops

/// ClassBlueprint element flag: static member (`static`).
export const ClassElemStatic: u8 = 1 << 0
/// ClassBlueprint element flag: private member (`#name`).
export const ClassElemPrivate: u8 = 1 << 1
/// ClassBlueprint element flag: computed key (`[expr]`).
export const ClassElemComputed: u8 = 1 << 2
/// ClassBlueprint element flag: getter (`get`).
export const ClassElemGetter: u8 = 1 << 3
/// ClassBlueprint element flag: setter (`set`).
export const ClassElemSetter: u8 = 1 << 4
/// ClassBlueprint element flag: field declaration (`x = expr`).
export const ClassElemField: u8 = 1 << 5
/// ClassBlueprint element flag: field has an initializer closure.
export const ClassElemHasInit: u8 = 1 << 6

// One deduplicated private name declared by a class.
struct PrivateSlotPlan {
    atom: u32
    flags: u8
    // Local register in the class's owner body holding this Private Name.
    owner_reg: u32
}

// Per-class plan built before body compilation.
view struct ClassPlan {
    class_id: u32
    owner_body_id: u32
    name_atom: u32
    has_super: bool
    // Explicit constructor body id, or -1 if a default constructor is synthesized.
    ctor_body_id: i32
    // Synthesized default constructor's CodeTable function index (valid when ctor_body_id < 0).
    default_ctor_fn: u32
    // Unique private names declared by this class, in declaration order.
    privates: mut []PrivateSlotPlan
}

// One private-name capture needed by a body (from its parent's register or capture).
struct PrivateCapPlan {
    class_id: u32
    atom: u32
    // Capture index in this body's `captures` array (assigned in BuildLayoutWith).
    cap_index: u32
    // Parent's private capture index, or -1 if captured directly from owner's local register.
    parent_priv_idx: i32
}

// Per-body private-name planning metadata.
view struct BodyClassPlan {
    // Classes owned directly by this body (their private-name registers live in this body).
    owned_classes: []u32
    // Private names captured by this body (from outer classes).
    priv_caps: mut []PrivateCapPlan
    // If this body is a private `ClassFieldInit`, its owning class and private name atom (else NoAtom).
    priv_field_class: u32
    priv_field_atom: u32
}

// Unit-wide class & private-name plan.
view struct ClassUnitPlan {
    classes: mut []ClassPlan
    bodies: mut []BodyClassPlan
}

// Key combining `(class_id, name_atom)` into a u64 map key.
PrivKey(class_id: u32, atom: u32): u64 {
    return (u64(class_id) << 32) | u64(atom)
}

// A private name from an enclosing eval caller has no class in this unit.
const EvalPrivateOwner: u32 = 0xffff_ffff

// Resolves `#atom` starting at `start_class_idx` up the enclosing class chain.
ResolvePrivateDeclClass(unit: &prism.ParseUnit, start_class_idx: i32, atom: u32): ?u32 {
    var c := start_class_idx
    for c >= 0 && int(c) < unit.classes.Len() {
        ci := &unit.classes[int(c)]
        for d in ci.decls {
            if d.name_atom == atom {
                return some(ci.class_id)
            }
        }
        c = ci.parent_class_id
    }
    for binding in unit.eval_privates {
        if binding.atom == atom {
            return some(EvalPrivateOwner)
        }
    }
    return none
}

// Builds the unit-wide class & private-name plan (O(classes + bodies + private_uses)).
BuildClassUnitPlan(a: &Arena, unit: &prism.ParseUnit, ctor_atom: u32): GenError!ClassUnitPlan from a {
    nc := unit.classes.Len()
    nb := unit.bodies.Len()
    if nc == 0 && unit.eval_privates.Len() == 0 {
        var empty_c := List[ClassPlan].New(a)
        var empty_b := List[BodyClassPlan].New(a)
        for _ in 0..nb {
            no_u32 := try a.Slice[u32](0)
            no_pcaps := try a.Slice[PrivateCapPlan](0)
            try empty_b.Push(BodyClassPlan(
                owned_classes: no_u32[..],
                priv_caps: no_pcaps,
                priv_field_class: 0,
                priv_field_atom: prism.NoAtom,
            ))
        }
        return ClassUnitPlan(classes: empty_c.Done(), bodies: empty_b.Done())
    }

    // 1. Initialize per-class plans with deduplicated private names.
    var cplans_list := List[ClassPlan].New(a)
    var owned_lists := List[List[u32]].New(a)
    for _ in 0..nb {
        try owned_lists.Push(List[u32].New(a))
    }
    for ci in 0..nc {
        info := &unit.classes[ci]
        var plist := List[PrivateSlotPlan].New(a)
        for d in info.decls {
            var found := false
            var pflag: u8 = ClassElemPrivate
            if d.is_static { pflag = pflag | ClassElemStatic }
            if d.is_getter { pflag = pflag | ClassElemGetter }
            if d.is_setter { pflag = pflag | ClassElemSetter }
            for k in 0..plist.Len() {
                if plist.Items()[k].atom == d.name_atom {
                    plist.ItemsMut()[k].flags = plist.Items()[k].flags | pflag
                    found = true
                    break
                }
            }
            if !found {
                try plist.Push(PrivateSlotPlan(atom: d.name_atom, flags: pflag, owner_reg: NoReg))
            }
        }
        pslice := try a.Slice[PrivateSlotPlan](plist.Len())
        for k in 0..plist.Len() {
            pslice[k] = plist.Items()[k]
        }
        try cplans_list.Push(ClassPlan(
            class_id: info.class_id,
            owner_body_id: info.owner_body_id,
            name_atom: prism.NoAtom,
            has_super: false,
            ctor_body_id: -1,
            default_ctor_fn: 0,
            privates: pslice,
        ))
        if int(info.owner_body_id) < nb {
            try owned_lists.ItemsMut()[int(info.owner_body_id)].Push(info.class_id)
        }
    }
    cplans := cplans_list.Done()

    // 2. Scan ClassDecl/ClassExpr nodes to record heritage, explicit ctors, and private field inits.
    pf_cls := try a.Slice[u32](nb)
    pf_atom := try a.Slice[u32](nb)
    for i in 0..nb {
        pf_cls[i] = 0
        pf_atom[i] = prism.NoAtom
    }
    for bi in 0..nb {
        br := &unit.bodies[bi]
        for node in br.nodes {
            if node.kind != prism.NodeKind.ClassDecl && node.kind != prism.NodeKind.ClassExpr {
                continue
            }
            cid := int(node.b)
            if cid >= nc {
                fail GenInternal(pos: node.pos)
            }
            ex_i := int(node.a)
            name_atom := br.extra[ex_i]
            super_expr := br.extra[ex_i + 1]
            elem_cnt := int(br.extra[ex_i + 2])
            cplans[cid].name_atom = name_atom
            cplans[cid].has_super = super_expr != 0
            for k in 0..elem_cnt {
                el := br.nodes[int(br.extra[ex_i + 3 + k])]
                if el.kind == prism.NodeKind.ClassMethod {
                    is_ctor := (el.flags & (prism.NodeFlagStatic | prism.NodeFlagPrivate | prism.NodeFlagComputed)) == 0 && el.b == ctor_atom && ctor_atom != prism.NoAtom
                    if is_ctor {
                        cplans[cid].ctor_body_id = Trunc[i32](br.extra[int(el.a) + 1])
                    }
                } else if el.kind == prism.NodeKind.ClassField && (el.flags & prism.NodeFlagPrivate) != 0 {
                    // Use the lexical key for private capture resolution.
                    if el.b != 0 && int(el.b) < nb {
                        pf_cls[int(el.b)] = Trunc[u32](cid)
                        pf_atom[int(el.b)] = br.nodes[int(el.a)].a
                    }
                }
            }
        }
    }

    // 3. Build private-name capture chains from every using body up to each class's owner body.
    var cap_lists := List[List[PrivateCapPlan]].New(a)
    var cap_maps := List[Map[u64, u32]].New(a)
    for _ in 0..nb {
        try cap_lists.Push(List[PrivateCapPlan].New(a))
        try cap_maps.Push(Map[u64, u32].New(a))
    }
    for bi in 0..nb {
        br := &unit.bodies[bi]
        // Private field initializer needs a capture for the private field it defines.
        if pf_atom[bi] != prism.NoAtom {
            _ = try EnsurePrivateCapChain(unit, &cplans[..], mut cap_lists, mut cap_maps, bi, pf_cls[bi], pf_atom[bi])
        }
        // A direct eval may mention any private name visible here. Capture
        // the nearest declaration once, including through intervening closures.
        if br.has_direct_eval {
            var visible := Set[u32].New(a)
            var cid := br.enclosing_class_idx
            for cid >= 0 {
                info := &unit.classes[int(cid)]
                for decl in info.decls {
                    if try visible.Add(decl.name_atom) {
                        _ = try EnsurePrivateCapChain(unit, &cplans[..], mut cap_lists, mut cap_maps, bi, info.class_id, decl.name_atom)
                    }
                }
                cid = info.parent_class_id
            }
            for binding in unit.eval_privates {
                if !visible.Has(&binding.atom) {
                    _ = try EnsurePrivateCapChain(unit, &cplans[..], mut cap_lists, mut cap_maps, bi, EvalPrivateOwner, binding.atom)
                }
            }
        }
        for pu in br.private_uses {
            decl_cls := ResolvePrivateDeclClass(unit, pu.class_idx, pu.name_atom) else {
                continue
            }
            _ = try EnsurePrivateCapChain(unit, &cplans[..], mut cap_lists, mut cap_maps, bi, decl_cls, pu.name_atom)
        }
    }

    var bplans_list := List[BodyClassPlan].New(a)
    for bi in 0..nb {
        ol := &owned_lists.Items()[bi]
        cl := &cap_lists.Items()[bi]
        oslice := try a.Slice[u32](ol.Len())
        for k in 0..ol.Len() {
            oslice[k] = ol.Items()[k]
        }
        cslice := try a.Slice[PrivateCapPlan](cl.Len())
        for k in 0..cl.Len() {
            cslice[k] = cl.Items()[k]
        }
        try bplans_list.Push(BodyClassPlan(
            owned_classes: oslice[..],
            priv_caps: cslice,
            priv_field_class: pf_cls[bi],
            priv_field_atom: pf_atom[bi],
        ))
    }
    return ClassUnitPlan(classes: cplans, bodies: bplans_list.Done())
}

// Ensures a capture chain for private name `(decl_cls, atom)` from `decl_body` down to `use_body`.
EnsurePrivateCapChain(
    unit: &prism.ParseUnit,
    cplans: &[]ClassPlan,
    cap_lists: mut List[List[PrivateCapPlan]],
    cap_maps: mut List[Map[u64, u32]],
    use_body: int,
    decl_cls: u32,
    atom: u32,
): GenError!i32 {
    key := PrivKey(decl_cls, atom)
    if existing := cap_maps.Items()[use_body].Get(&key) {
        return Trunc[i32](*existing)
    }
    if decl_cls == EvalPrivateOwner && use_body == 0 {
        // The root is an eval frame. Its private captures come directly
        // from the caller's closure, which need not be its lexical home.
        for binding in unit.eval_privates {
            if binding.atom == atom {
                idx := Trunc[u32](cap_lists.Items()[use_body].Len())
                try cap_lists.ItemsMut()[use_body].Push(PrivateCapPlan(
                    class_id: decl_cls, atom: atom, cap_index: 0,
                    parent_priv_idx: Trunc[i32](binding.capture),
                ))
                try cap_maps.ItemsMut()[use_body].Set(key, idx)
                return Trunc[i32](idx)
            }
        }
        fail GenInternal(pos: unit.bodies[use_body].start_pos)
    }
    owner := if decl_cls == EvalPrivateOwner { -1 } else { int(cplans[int(decl_cls)].owner_body_id) }
    if use_body == owner {
        // Computed keys can read the owner register directly.
        return -1
    }
    parent := unit.bodies[use_body].parent_body_id
    if parent < 0 {
        fail GenInternal(pos: unit.bodies[use_body].start_pos)
    }
    var p_idx: i32 = -1
    if int(parent) != owner {
        p_idx = try EnsurePrivateCapChain(unit, cplans, cap_lists, cap_maps, int(parent), decl_cls, atom)
    }
    idx := Trunc[u32](cap_lists.Items()[use_body].Len())
    try cap_lists.ItemsMut()[use_body].Push(PrivateCapPlan(
        class_id: decl_cls,
        atom: atom,
        cap_index: 0,
        parent_priv_idx: p_idx,
    ))
    try cap_maps.ItemsMut()[use_body].Set(key, idx)
    return Trunc[i32](idx)
}

// Looks up the owner body's local register for private name `(class_id, atom)`.
FindPrivateOwnerReg(cplans: []ClassPlan, class_id: u32, atom: u32, pos: u32): GenInternal!u32 {
    cp := &cplans[int(class_id)]
    for p in cp.privates {
        if p.atom == atom {
            if p.owner_reg == NoReg {
                fail GenInternal(pos: pos)
            }
            return p.owner_reg
        }
    }
    fail GenInternal(pos: pos)
}

// Synthesizes and installs a verified default constructor for a class without an explicit `constructor`
// (ECMA-262 15.7.14 steps 10-12: base ctor `constructor() {}`, derived ctor `constructor(...args) { super(...args); }`).
SynthesizeDefaultCtor[S: RecordSink](
    a: &Arena,
    unit: &prism.ParseUnit,
    map: &AtomMap,
    cp: &ClassPlan,
    sink: mut S,
): GenError!u32 {
    kind := if cp.has_super { FunctionKind.DerivedCtor } else { FunctionKind.BaseCtor }
    var cb := CodeBuilder.New(a, kind, 0)
    var flags: u16 = FlagStrict | FlagNeedsHomeObject
    if !cp.has_super {
        flags = flags | FlagSimpleParams
    }
    cb.SetFlags(flags)
    name_atom := if cp.name_atom != prism.NoAtom { map.Of(cp.name_atom) } else { 0 }
    cls := &unit.classes[int(cp.class_id)]
    cb.SetMetadata(name_atom, cls.start_pos, cls.end_pos - cls.start_pos)
    if !cp.has_super {
        cb.SetRegisters(0, 1)
        _ = try cb.Emit(ops.Op.LdUndef, &[OpReg(1)])
        _ = try cb.Emit(ops.Op.Return, &[OpReg(1)])
    } else {
        cb.SetRegisters(0, 2)
        slot := try cb.AllocSlot(ops.OpMetaOf(ops.Op.SuperCallSpread).slot_kind)
        _ = try cb.Emit(ops.Op.LdSuperConstructor, &[OpReg(2)])
        _ = try cb.Emit(ops.Op.CreateRest, &[OpReg(1), OpImm(0)])
        _ = try cb.Emit(ops.Op.SuperCallSpread, &[OpReg(2), OpReg(1), OpReg(2), OpSlot(slot)])
        _ = try cb.Emit(ops.Op.Return, &[OpReg(0)])
    }
    rec := try cb.Build()
    return try sink.Make(&rec, NoSourceBody)
}

// A computed key reads a fresh local identity. Closures capture that same
// value, even when the surrounding body evaluates another class later.
FnGen.PrivateKey(mut self, atom: u32, pos: u32): GenError!Val {
    decl_cls := ResolvePrivateDeclClass(self.unit, self.active_private_class, atom) else {
        fail GenInternal(pos: pos)
    }
    if decl_cls != EvalPrivateOwner && int(self.class_plans.classes[int(decl_cls)].owner_body_id) == self.body {
        local := try FindPrivateOwnerReg(self.class_plans.classes[..], decl_cls, atom, pos)
        return Val(reg: local, temp: false)
    }
    for pc in self.lay.priv_caps {
        if pc.class_id == decl_cls && pc.atom == atom {
            reg := try self.Temp()
            try self.E2(ops.Op.LdCapture, OpReg(reg), OpCapture(pc.cap_index))
            return Val(reg: reg, temp: true)
        }
    }
    fail GenInternal(pos: pos)
}

// `class Name [extends Super] { ... }` (ECMA-262 15.7.15 BindingClassDeclarationEvaluation).
FnGen.ClassDecl(mut self, node: u32, n: prism.AstNode): GenError!void {
    ex_i := int(n.a)
    name_atom := self.br.extra[ex_i]
    cls := try self.EmitClass(node, n, none, NoReg)
    d := self.DeclIn(self.cur_scope, name_atom) else {
        self.Release(cls)
        fail GenInternal(pos: n.pos)
    }
    p := try self.PlaceOfLocalDecl(d, n.pos)
    try self.Init(&p, cls.reg)
    self.Release(cls)
}

// `class [Name] [extends Super] { ... }` expression (ECMA-262 15.7.16).
FnGen.ClassExpr(mut self, node: u32, n: prism.AstNode, dst: ?u32): GenError!Val {
    return try self.EmitClass(node, n, dst, NoReg)
}

// One evaluated computed key for a class element, kept alive across method/field setup.
struct SavedClassKey {
    elem_idx: int
    reg: u32
}

// Emits ClassDefinitionEvaluation (ECMA-262 15.7.14) for both ClassDecl and ClassExpr.
FnGen.EmitClass(mut self, node: u32, n: prism.AstNode, dst: ?u32, name_reg: u32): GenError!Val {
    ex_i := int(n.a)
    name_atom := self.br.extra[ex_i]
    super_expr := self.br.extra[ex_i + 1]
    elem_cnt := int(self.br.extra[ex_i + 2])
    elems := self.br.extra[ex_i + 3..ex_i + 3 + elem_cnt]
    cls_id := int(n.b)
    cplans := self.class_plans
    if cls_id >= cplans.classes.Len() {
        fail GenInternal(pos: n.pos)
    }
    cp := &cplans.classes[cls_id]

    // Allocate result register FIRST to maintain strict TEMP-LIFO stack discipline.
    cls_val := try self.Dest(dst)

    // Steps 3-5: Enter the class's own lexical scope with its name in TDZ.
    parent_reg := try self.Temp()
    outer_scope := self.cur_scope
    cls_scope := try self.OpenScope(prism.ScopeOpener(node, false), prism.ScopeKind.Class, outer_scope)
    save_dyn := try self.InitScope(cls_scope)
    // Step 6: ClassHeritage can close over the uninitialized inner binding.
    if super_expr != 0 {
        _ = try self.Expr(super_expr, some(parent_reg))
    } else {
        try self.E1(ops.Op.LdNull, OpReg(parent_reg))
    }

    // Create private identities before a computed key can use or capture one.
    outer_private := self.active_private_class
    self.active_private_class = Trunc[i32](cls_id)
    for pr in cp.privates {
        if pr.owner_reg != NoReg {
            try self.E2(ops.Op.NewPrivateName, OpReg(pr.owner_reg), try self.AtomK(pr.atom))
        }
    }

    // Step 18: Evaluate all computed element keys in declaration order before defining members.
    var saved_keys := List[SavedClassKey].New(self.a)
    var need_proto := false
    for idx in 0..elem_cnt {
        el := self.br.nodes[int(elems[idx])]
        self.pos = el.pos
        if el.kind == prism.NodeKind.ClassMethod {
            is_static := (el.flags & prism.NodeFlagStatic) != 0
            is_private := (el.flags & prism.NodeFlagPrivate) != 0
            is_computed := (el.flags & prism.NodeFlagComputed) != 0
            is_ctor := !is_static && !is_private && !is_computed && el.b == self.atoms.constructor && self.atoms.constructor != prism.NoAtom
            if !is_ctor && !is_static && !is_private {
                need_proto = true
            }
            if is_computed {
                key_n := self.br.extra[int(el.a)]
                kr := try self.KeyValue(key_n)
                try saved_keys.Push(SavedClassKey(elem_idx: idx, reg: kr))
            }
        } else if el.kind == prism.NodeKind.ClassField && self.FieldNeedsKey(el) {
            kr := try self.KeyValue(el.a)
            try saved_keys.Push(SavedClassKey(elem_idx: idx, reg: kr))
        }
    }

    self.active_private_class = outer_private

    // Build ClassBlueprint payload:
    // Header: name_atom(u32), has_super(u8), priv_count(u32), field_count(u32)
    // Privates: N * (atom(u32), flags(u8), owner_reg(u16))
    // Instance fields: M * (flags(u8), atom(u32), key_reg(u16), init_fn_idx(u32))
    var bp := List[u8].New(self.a)
    bp_name := if cp.name_atom != prism.NoAtom { self.map.Of(cp.name_atom) } else { 0 }
    try PushU32LE(mut bp, bp_name)
    try bp.Push(if cp.has_super { 1 } else { 0 })
    try PushU32LE(mut bp, Trunc[u32](cp.privates.Len()))
    var inst_field_count: u32 = 0
    for idx in 0..elem_cnt {
        el := self.br.nodes[int(elems[idx])]
        if el.kind == prism.NodeKind.ClassField && (el.flags & prism.NodeFlagStatic) == 0 {
            inst_field_count += 1
        }
    }
    try PushU32LE(mut bp, inst_field_count)
    for pr in cp.privates {
        try PushU32LE(mut bp, self.map.Of(pr.atom))
        try bp.Push(pr.flags)
        try PushU16LE(mut bp, if pr.owner_reg != NoReg { Trunc[u16](pr.owner_reg) } else { 0xFFFF })
    }
    for idx in 0..elem_cnt {
        el := self.br.nodes[int(elems[idx])]
        if el.kind != prism.NodeKind.ClassField || (el.flags & prism.NodeFlagStatic) != 0 {
            continue
        }
        var fflags: u8 = ClassElemField
        is_priv := (el.flags & prism.NodeFlagPrivate) != 0
        is_comp := self.FieldNeedsKey(el)
        if is_priv { fflags = fflags | ClassElemPrivate }
        if is_comp { fflags = fflags | ClassElemComputed }
        if el.b != 0 { fflags = fflags | ClassElemHasInit }
        try bp.Push(fflags)
        var fatom: u32 = 0
        var fkreg: u16 = 0xFFFF
        if is_priv {
            fatom = self.map.Of(self.br.nodes[int(el.a)].a)
        } else if is_comp {
            fkreg = Trunc[u16](FindSavedKey(saved_keys.Items(), idx))
        } else if atom := self.StaticKey(self.br.nodes[int(el.a)], false) {
            fatom = self.map.Of(atom)
        }
        try PushU32LE(mut bp, fatom)
        try PushU16LE(mut bp, fkreg)
        init_fn := if el.b != 0 && int(el.b) < self.fn_index.Len() { self.fn_index[int(el.b)] } else { 0xFFFF_FFFF }
        try PushU32LE(mut bp, init_fn)
    }

    // Append private methods/accessors & uninitialized static private fields trailer:
    // `u32 count`, then `count * (u32 priv_idx, u8 flags, u32 fn_index)`.
    var pm_count: u32 = 0
    for idx in 0..elem_cnt {
        el := self.br.nodes[int(elems[idx])]
        if el.kind == prism.NodeKind.ClassMethod && (el.flags & prism.NodeFlagPrivate) != 0 {
            pm_count += 1
        } else if el.kind == prism.NodeKind.ClassField && (el.flags & prism.NodeFlagPrivate) != 0 && (el.flags & prism.NodeFlagStatic) != 0 && el.b == 0 {
            pm_count += 1
        }
    }
    if pm_count > 0 {
        try PushU32LE(mut bp, pm_count)
        for idx in 0..elem_cnt {
            el := self.br.nodes[int(elems[idx])]
            if el.kind == prism.NodeKind.ClassMethod && (el.flags & prism.NodeFlagPrivate) != 0 {
                var pidx: u32 = 0xFFFF_FFFF
                for pi in 0..cp.privates.Len() {
                    if cp.privates[pi].atom == el.b {
                        pidx = Trunc[u32](pi)
                        break
                    }
                }
                var mflags: u8 = ClassElemPrivate
                if (el.flags & prism.NodeFlagStatic) != 0 { mflags = mflags | ClassElemStatic }
                if (el.flags & prism.NodeFlagGetter) != 0 { mflags = mflags | ClassElemGetter }
                if (el.flags & prism.NodeFlagSetter) != 0 { mflags = mflags | ClassElemSetter }
                body_id := self.br.extra[int(el.a) + 1]
                mfn := if int(body_id) < self.fn_index.Len() { self.fn_index[int(body_id)] } else { 0xFFFF_FFFF }
                try PushU32LE(mut bp, pidx)
                try bp.Push(mflags)
                try PushU32LE(mut bp, mfn)
            } else if el.kind == prism.NodeKind.ClassField && (el.flags & prism.NodeFlagPrivate) != 0 && (el.flags & prism.NodeFlagStatic) != 0 && el.b == 0 {
                patom := self.br.nodes[int(el.a)].a
                var pidx: u32 = 0xFFFF_FFFF
                for pi in 0..cp.privates.Len() {
                    if cp.privates[pi].atom == patom {
                        pidx = Trunc[u32](pi)
                        break
                    }
                }
                try PushU32LE(mut bp, pidx)
                try bp.Push(ClassElemPrivate | ClassElemStatic | ClassElemField)
                try PushU32LE(mut bp, 0xFFFF_FFFF)
            }
        }
    }

    self.pos = n.pos
    ctor_fn_idx := if cp.ctor_body_id >= 0 { self.fn_index[int(cp.ctor_body_id)] } else { cp.default_ctor_fn }
    ctor_k := try self.cb.consts.AddFunction(ctor_fn_idx)
    bp_k := try self.cb.consts.AddClassBlueprint(Trunc[u32](cp.privates.Len()), bp.Items())

    // Step 11-16: Emit CreateClass d, ctor, parent, bp.
    try self.E4(ops.Op.CreateClass, OpReg(cls_val.reg), OpConst(ctor_k), OpReg(parent_reg), OpConst(bp_k))
    // Step 16. A computed property key names the constructor before static
    // initializers observe it or a member named "name" replaces it.
    if name_reg != NoReg {
        try self.E3(ops.Op.SetFunctionName, OpReg(cls_val.reg), OpReg(name_reg), OpImm(NamePrefixNone))
    }
    if cp.ctor_body_id >= 0 {
        self.MarkValueCaptured(Trunc[u32](cp.ctor_body_id))
    }

    // Load `cls.prototype` if any public instance method/accessor needs it.
    var proto_reg := NoReg
    if need_proto {
        proto_reg = try self.Temp()
        proto_atom := self.map.ResolveKnown(self.atoms.prototype, "prototype")
        pk := try self.cb.consts.AddAtom(proto_atom, "prototype")
        try self.S3(ops.Op.GetNamed, OpReg(proto_reg), OpReg(cls_val.reg), OpConst(pk))
    }

    // Step 22: Define methods, getters, setters, and instantiate closures for private methods & instance field initializers.
    for idx in 0..elem_cnt {
        el := self.br.nodes[int(elems[idx])]
        self.pos = el.pos
        if el.kind == prism.NodeKind.ClassMethod {
            is_static := (el.flags & prism.NodeFlagStatic) != 0
            is_private := (el.flags & prism.NodeFlagPrivate) != 0
            is_computed := (el.flags & prism.NodeFlagComputed) != 0
            is_ctor := !is_static && !is_private && !is_computed && el.b == self.atoms.constructor && self.atoms.constructor != prism.NoAtom
            if is_ctor {
                continue
            }
            key_n := self.br.extra[int(el.a)]
            body_id := self.br.extra[int(el.a) + 1]
            if is_private {
                // Create private method/accessor closure (binds captures & satisfies LV5/LV12).
                f := try self.Temp()
                try self.Closure(body_id, f)
                self.Free(f)
                continue
            }
            target_obj := if is_static { cls_val.reg } else { proto_reg }
            try self.EmitClassMethod(target_obj, el, key_n, body_id, saved_keys.Items(), idx)
        } else if el.kind == prism.NodeKind.ClassField && (el.flags & prism.NodeFlagStatic) == 0 && el.b != 0 {
            // Instantiate instance field initializer closure (captures enclosing lexical scope + private names, LV5/LV12).
            f := try self.Temp()
            try self.Closure(el.b, f)
            self.Free(f)
        }
    }

    if proto_reg != NoReg {
        self.Free(proto_reg)
    }

    // Step 26: Initialize inner class name binding before running static fields & static blocks.
    if name_atom != prism.NoAtom {
        if inner_d := self.DeclIn(cls_scope, name_atom) {
            inner_p := try self.PlaceOfLocalDecl(inner_d, n.pos)
            try self.Init(&inner_p, cls_val.reg)
        }
    }

    // Step 33: Evaluate static fields and static blocks in exact source declaration order with `this = cls`.
    for idx in 0..elem_cnt {
        el := self.br.nodes[int(elems[idx])]
        self.pos = el.pos
        if el.kind == prism.NodeKind.ClassStaticBlock {
            f := try self.Temp()
            try self.Closure(el.a, f)
            run := OpRegRun(self.temp_base + self.temp_top, 0)
            try self.S4(ops.Op.Call, OpReg(f), OpReg(f), OpReg(cls_val.reg), run)
            self.Free(f)
        } else if el.kind == prism.NodeKind.ClassField && (el.flags & prism.NodeFlagStatic) != 0 {
            try self.EmitStaticField(cls_val.reg, el, saved_keys.Items(), idx)
        }
    }

    // Free saved computed keys in LIFO order.
    var ki := saved_keys.Len()
    for ki > 0 {
        ki -= 1
        self.Free(saved_keys.Items()[ki].reg)
    }
    try self.CloseScope(outer_scope, save_dyn)
    self.Free(parent_reg)
    return cls_val
}

// Finds the saved register for computed class element `elem_idx`.
FindSavedKey(keys: []SavedClassKey, elem_idx: int): u32 {
    for sk in keys {
        if sk.elem_idx == elem_idx {
            return sk.reg
        }
    }
    return 0xFFFF
}

// Defines one public prototype or static method/getter/setter on `target_obj` (`flags = 0`, non-enumerable).
FnGen.EmitClassMethod(
    mut self,
    target_obj: u32,
    el: prism.AstNode,
    key_n: u32,
    body_id: u32,
    saved_keys: []SavedClassKey,
    elem_idx: int,
): GenError!void {
    computed := (el.flags & prism.NodeFlagComputed) != 0
    var k: u32 = 0
    var owns_k := false
    static_name := if !computed { self.StaticKey(self.br.nodes[int(key_n)], false) } else { none }
    if computed {
        k = FindSavedKey(saved_keys, elem_idx)
    } else if atom := static_name {
        k = try self.Temp()
        owns_k = true
        try self.E2(ops.Op.LdConst, OpReg(k), try self.AtomK(atom))
    } else {
        k = try self.KeyValue(key_n)
        owns_k = true
    }
    f := try self.Temp()
    try self.Closure(body_id, f)
    getter := (el.flags & prism.NodeFlagGetter) != 0
    setter := (el.flags & prism.NodeFlagSetter) != 0
    if getter || setter || static_name.IsNone() {
        prefix := if getter { NamePrefixGet } else if setter { NamePrefixSet } else { NamePrefixNone }
        try self.E3(ops.Op.SetFunctionName, OpReg(f), OpReg(k), OpImm(prefix))
    }
    op := if getter { ops.Op.DefineGetter } else if setter { ops.Op.DefineSetter } else { ops.Op.DefineMethod }
    // Class methods and accessors are non-enumerable (ECMA-262 15.7.14: flags = 0).
    try self.E4(op, OpReg(target_obj), OpReg(k), OpReg(f), OpImm(0))
    self.Free(f)
    if owns_k {
        self.Free(k)
    }
}

// Numeric and non-atom keys need ToPropertyKey just as computed keys do.
FnGen.FieldNeedsKey(&self, el: prism.AstNode): bool {
    return (el.flags & prism.NodeFlagPrivate) == 0 &&
        ((el.flags & prism.NodeFlagComputed) != 0 || self.StaticKey(self.br.nodes[int(el.a)], false).IsNone())
}

// Evaluates and defines one static class field (public or private) on `cls_reg`.
FnGen.EmitStaticField(mut self, cls_reg: u32, el: prism.AstNode, saved_keys: []SavedClassKey, elem_idx: int): GenError!void {
    is_private := (el.flags & prism.NodeFlagPrivate) != 0
    is_computed := self.FieldNeedsKey(el)
    val := try self.Temp()
    if el.b != 0 {
        f := try self.Temp()
        try self.Closure(el.b, f)
        run := if is_computed { OpRegRun(FindSavedKey(saved_keys, elem_idx), 1) } else { OpRegRun(self.temp_base + self.temp_top, 0) }
        try self.S4(ops.Op.Call, OpReg(val), OpReg(f), OpReg(cls_reg), run)
        self.Free(f)
    } else {
        try self.E1(ops.Op.LdUndef, OpReg(val))
    }
    // Private static fields with initializers already emitted DefinePrivate inside their FieldInit closure.
    if !is_private {
        if is_computed {
            kr := FindSavedKey(saved_keys, elem_idx)
            try self.S3(ops.Op.DefineKeyed, OpReg(cls_reg), OpReg(kr), OpReg(val))
        } else if atom := self.StaticKey(self.br.nodes[int(el.a)], false) {
            try self.S3(ops.Op.DefineNamed, OpReg(cls_reg), try self.AtomK(atom), OpReg(val))
        } else {
            kr := try self.KeyValue(el.a)
            try self.S3(ops.Op.DefineKeyed, OpReg(cls_reg), OpReg(kr), OpReg(val))
            self.Free(kr)
        }
    }
    self.Free(val)
}
