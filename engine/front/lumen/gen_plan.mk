// Why: compiling inner functions before their parents requires determining compile order, register
// layouts, cell partitions, and captures upfront.
//
// What: BodyTree, FnLayout, UnitPlan, and pre-pass layout/capture planning routines.
//
// How: orders all bodies post-order, partitions registers into plain locals followed by cell registers
// so sibling scopes reuse slots without mixing cell and value types, and resolves captures to parent
// places.

import prism

/// No register: a binding that lives in the global object, the script scope or a module.
const NoReg: u32 = 0xFFFF_FFFF

// No capture slot.
const NoCap: i32 = -1

// The body tree of a unit: each body's children (CSR) and a post-order, children first.
view struct BodyTree {
    child_start: []u32
    child_ids: []u32
    post: []u32
}

// Builds the tree from each body's parent link: a counting sort for the children, then an
// iterative depth-first walk for the post-order. O(bodies).
BuildBodyTree(a: &Arena, bodies: []prism.BodyRecord): OutOfMemory!BodyTree from a {
    n := bodies.Len()
    start := try a.Slice[u32](n + 1)
    for i in 0..(n + 1) {
        start[i] = 0
    }
    for b in bodies {
        if b.parent_body_id >= 0 && int(b.parent_body_id) < n {
            start[int(b.parent_body_id) + 1] += 1
        }
    }
    for i in 0..n {
        start[i + 1] += start[i]
    }
    ids := try a.Slice[u32](n)
    fill := try a.Slice[u32](n)
    for i in 0..n {
        fill[i] = start[i]
    }
    for i in 0..n {
        p := bodies[i].parent_body_id
        if p >= 0 && int(p) < n {
            ids[int(fill[int(p)])] = Trunc[u32](i)
            fill[int(p)] += 1
        }
    }
    // Iterative post-order from the root: `fill` is reused as each body's next-child cursor.
    post := try a.Slice[u32](n)
    var count := 0
    var stack := List[u32].New(a)
    if n > 0 {
        try stack.Push(0)
        fill[0] = start[0]
    }
    for stack.Len() > 0 {
        top := int(stack.Items()[stack.Len() - 1])
        if fill[top] < start[top + 1] {
            c := ids[int(fill[top])]
            fill[top] += 1
            fill[int(c)] = start[int(c)]
            try stack.Push(c)
        } else {
            post[count] = Trunc[u32](top)
            count += 1
            _ = stack.Pop()
        }
    }
    return BodyTree(child_start: start[..], child_ids: ids[..], post: post[0..count])
}

// Whether body `b` needs its enclosing function's `this` lexically (ECMA-262 10.2.1: an arrow
// has no own `this`): it reads `this` or has a direct `eval`, or an arrow child of it does.
// Filled in post-order, so each arrow sees its children's answer.
ComputeLexicalThis(a: &Arena, bodies: []prism.BodyRecord, tree: &BodyTree): OutOfMemory![]bool from a {
    n := bodies.Len()
    need := try a.Slice[bool](n)
    for i in 0..n {
        need[i] = false
    }
    for b in tree.post {
        bi := int(b)
        br := &bodies[bi]
        var v := br.uses_this || br.has_direct_eval || br.uses_super_prop || br.uses_super_call
        for k in int(tree.child_start[bi])..int(tree.child_start[bi + 1]) {
            c := int(tree.child_ids[k])
            if bodies[c].kind.IsArrow() && need[c] {
                v = true
            }
        }
        need[bi] = v
    }
    return need[..]
}

// Whether body `b` needs its enclosing function's `new.target` lexically (ECMA-262 13.3.12.1):
// true for an arrow that captures `new.target`, and for a non-arrow that has an arrow child needing it.
ComputeLexicalNewTarget(a: &Arena, bodies: []prism.BodyRecord, scopes: []prism.BodyScope, tree: &BodyTree): OutOfMemory![]bool from a {
    n := bodies.Len()
    need := try a.Slice[bool](n)
    for i in 0..n {
        need[i] = false
    }
    for b in tree.post {
        bi := int(b)
        var v := bodies[bi].kind.IsArrow() && scopes[bi].captures_new_target
        for k in int(tree.child_start[bi])..int(tree.child_start[bi + 1]) {
            c := int(tree.child_ids[k])
            if bodies[c].kind.IsArrow() && need[c] {
                v = true
            }
        }
        need[bi] = v
    }
    return need[..]
}

// Whether a non-arrow sloppy body `b` must store its `arguments` object in a shared `Cell`
// (`args_cell`) because an arrow captures `arguments` and either `b` or a capturing arrow writes it
// (eliminating Refusal.LexicalArgumentsWrite).
ComputeArgsCell(a: &Arena, bodies: []prism.BodyRecord, scopes: []prism.BodyScope, tree: &BodyTree, args_atom: u32): OutOfMemory![]bool from a {
    n := bodies.Len()
    need := try a.Slice[bool](n)
    has_cap := try a.Slice[bool](n)
    has_write := try a.Slice[bool](n)
    for i in 0..n {
        need[i] = false
        has_cap[i] = false
        has_write[i] = false
    }
    if args_atom == prism.NoAtom {
        return need[..]
    }
    for b in tree.post {
        bi := int(b)
        br := &bodies[bi]
        bs := &scopes[bi]
        var self_writes := br.has_sloppy_direct_eval
        if !self_writes {
            for r in bs.resolutions {
                if r.name_atom == args_atom && r.is_write && (r.kind == prism.ResolutionKind.Global || r.kind == prism.ResolutionKind.Dynamic) {
                    self_writes = true
                    break
                }
            }
        }
        var child_cap := false
        var child_write := false
        for k in int(tree.child_start[bi])..int(tree.child_start[bi + 1]) {
            c := int(tree.child_ids[k])
            if bodies[c].kind.IsArrow() {
                child_cap = child_cap || has_cap[c]
                child_write = child_write || has_write[c]
            }
        }
        if br.kind.IsArrow() {
            has_cap[bi] = bs.captures_arguments || child_cap
            has_write[bi] = self_writes || child_write
        } else if !br.strict && child_cap && (self_writes || child_write) {
            need[bi] = true
        }
    }
    return need[..]
}

// Where a binding of a body lives (scope resolution table and register allocation).
view struct FnLayout {
    // A: the declared parameters, registers 1 to A.
    params: u32
    // L: the local registers A+1 to A+L; temporaries start at A+1+L.
    locals: u32
    // Per declaration: its register, or the register holding its cell; NoReg for a global.
    decl_reg: []u32
    // Prism's register and cell ordinals (BindingDecl.slot_index) to declaration ids.
    reg_decl: []u32
    cell_decl: []u32
    // The declarations of each scope, in declaration order (CSR over BodyScope.scopes), and each
    // (scope, atom)'s first declaration, keyed DeclKey.
    scope_start: []u32
    scope_decls: []u32
    decl_index: Map[u64, u32]
    // The body's capture descriptors: Prism's, translated, then the synthetic ones; and per
    // descriptor whether its binding has a TDZ (let, const, class), so a cell capture of it is
    // read with LdCellChecked and the record marks it TDZ-capable.
    caps: []CaptureDesc
    cap_tdz: []bool
    // Per Prism capture (`bs.captures` order), whether its binding is immutable (`const`, `using`, an import),
    // so the `names` entry is marked ConstBindingFlag for the debugger.
    cap_const: []bool
    // The first register of the cell area: the bound cells' registers are cell_base and up, above
    // every plain binding's, so a register holds a cell in every scope or in none (the verifier's
    // static cell typing); per cell register (from cell_base), whether any binding it holds
    // has a TDZ, so every load of it is checked.
    cell_base: u32
    cell_tdz: []bool
    // Synthetic capture slots: lexical `this`, `arguments`, `new.target`, and `dynenv`, or NoCap.
    this_cap: i32
    args_cap: i32
    new_target_cap: i32
    dynenv_cap: i32
    // The register of the `arguments` object, or NoReg.
    args_reg: u32
    // A `var arguments` binding that is a cell, which starts holding the object (10.2.11 step
    // 28.f.i.4), or -1.
    args_decl: i32
    // In a body with a `dynenv` chain and no declared `arguments`, or a sloppy body whose `arguments`
    // is captured & written by an arrow, the cell holding the arguments object; NoReg otherwise.
    args_cell: u32
    // Hidden local register holding `new.target` for child arrows that capture it, or NoReg.
    new_target_reg: u32
    // Hidden local TDZ cell register holding derived-constructor `this` for arrows, or NoReg.
    derived_this_cell: u32
    // The register holding the current DynEnv entry, or NoReg.
    dynenv_reg: u32
    // A TDZ register that carries the hole into each `NewCell` of a TDZ cell, or NoReg.
    hole_reg: u32
    // The register a `return` value travels in through unwinding contexts, or NoReg.
    ret_reg: u32
    // A script's completion value (16.1.6 ScriptEvaluation, UpdateEmpty), or NoReg.
    completion_reg: u32
    // Generator/async object register populated by `GenStart` and preserved across suspends, or NoReg.
    gen_reg: u32
    // Private-name capture mappings for this body.
    priv_caps: []PrivateCapPlan
    // For a private ClassFieldInit body, the capture index of its private name (else NoCap).
    priv_field_cap: i32
}

// The parent's facts a child's layout reads: its layout, its declarations and whether it is an
// arrow.
struct ParentRef {
    layout: &FnLayout
    bs: &prism.BodyScope
    is_arrow: bool
}

// Builds body `bi`'s layout: parameters in registers 1 to A; every other register
// binding, then every cell, in the locals area, each scope's bindings above its parent scope's,
// so sibling scopes reuse the same registers; a scope's cells contiguous, as PushStaticScope's
// `cells` run needs. Plain bindings and cells reuse registers only among themselves, so a cell
// register is a cell register in every scope (the verifier types cells statically).
// O(declarations + scopes + captures).
BuildLayout(
    a: &Arena,
    br: &prism.BodyRecord,
    bs: &prism.BodyScope,
    parent: ?ParentRef,
    need_this: bool,
    need_nt: bool,
    need_args_cell: bool,
    arguments_atom: u32,
    class_plans: mut ClassUnitPlan,
    bi: int,
): GenError!FnLayout from a {
    return try BuildLayoutWith(a, br, bs, parent, need_this, need_nt, need_args_cell, arguments_atom, false, false, class_plans, bi)
}

BuildLayoutWith(
    a: &Arena,
    br: &prism.BodyRecord,
    bs: &prism.BodyScope,
    parent: ?ParentRef,
    need_this: bool,
    need_nt: bool,
    need_args_cell: bool,
    arguments_atom: u32,
    isolated_root: bool,
    in_eval_unit: bool,
    class_plans: mut ClassUnitPlan,
    bi: int,
): GenError!FnLayout from a {
    // The internal initializer of a computed field receives its already
    // evaluated key as the first argument, available during NamedEvaluation.
    dynamic_field := br.kind == prism.FunctionKind.ClassFieldInit && br.name_atom == prism.NoAtom
    derived_eval := br.kind == prism.FunctionKind.Eval && br.allow_super_call
    params := if derived_eval { EvalThisCell } else if br.kind == prism.FunctionKind.Eval || dynamic_field { 1 } else { u32(br.declared_param_count) }
    nd := bs.decls.Len()
    decl_reg := try a.Slice[u32](nd)
    for i in 0..nd {
        decl_reg[i] = NoReg
    }
    buckets := try BucketDecls(a, bs)
    scope_start := buckets.start
    scope_decls := buckets.decls
    decl_index := try IndexDecls(a, bs)
    try AssignParamRegs(br, bs, &decl_index, decl_reg)
    tops := try StackLocals(a, bs, scope_start, scope_decls, decl_reg, params, br.start_pos)
    cell_base := params + 1 + tops.plain
    cell_tdz := try a.Slice[bool](int(tops.cells))
    for i in 0..cell_tdz.Len() {
        cell_tdz[i] = false
    }
    for d in 0..nd {
        dec := &bs.decls[d]
        if dec.storage == prism.BindingStorage.Cell && decl_reg[d] != NoReg && decl_reg[d] > params {
            // StackLocals left the cell's slot in its cell area.
            decl_reg[d] = cell_base + decl_reg[d] - params - 1
            if dec.has_tdz {
                cell_tdz[int(decl_reg[d] - cell_base)] = true
            }
        }
    }
    caps := try BuildCaptures(a, br, bs, parent, need_this, isolated_root, in_eval_unit, class_plans, bi)
    cap_const := try CaptureConstPlan(a, bs, parent, isolated_root, br.start_pos)
    // Hidden registers above the bound ones: `arguments` and its cell, `new.target`, derived `this` cell,
    // `dynenv`, owned class private-name registers, the hole carrier, return value and completion value.
    var locals := tops.plain + tops.cells
    args := ArgumentsTarget(bs, decl_reg[..], arguments_atom, mut locals, params)
    want_args_cell := NeedsArgumentsEntry(br, bs, args.reg, args.decl, &caps) || (!br.kind.IsArrow() && args.reg != NoReg && args.decl < 0 && need_args_cell)
    args_cell := if want_args_cell { NextLocal(mut locals, params) } else { NoReg }
    new_target_reg := if !br.kind.IsArrow() && need_nt { NextLocal(mut locals, params) } else { NoReg }
    derived_this_cell := if derived_eval { EvalThisCell } else if bs.this_mode == prism.ThisMode.DerivedCtorCell { NextLocal(mut locals, params) } else { NoReg }
    dynenv_reg := if bs.uses_dynenv || in_eval_unit { NextLocal(mut locals, params) } else { NoReg }
    hole_reg := if HasTdzCell(bs) { NextLocal(mut locals, params) } else { NoReg }
    need_gen := IsGeneratorKind(br.kind) || IsAsyncFnKind(br.kind)
    ret_reg := if MayUnwind(br, bs) || need_gen { NextLocal(mut locals, params) } else { NoReg }
    completion_reg := if br.kind == prism.FunctionKind.Script || br.kind == prism.FunctionKind.Eval { NextLocal(mut locals, params) } else { NoReg }
    gen_reg := if need_gen { NextLocal(mut locals, params) } else { NoReg }
    // Allocate local registers for private names of classes owned directly by this body.
    for cid in class_plans.bodies[bi].owned_classes {
        cp := mut class_plans.classes[int(cid)]
        for pi in 0..cp.privates.Len() {
            cp.privates[pi].owner_reg = NextLocal(mut locals, params)
        }
    }
    var priv_field_cap := NoCap
    if class_plans.bodies[bi].priv_field_atom != prism.NoAtom {
        pf_cls := class_plans.bodies[bi].priv_field_class
        pf_atom := class_plans.bodies[bi].priv_field_atom
        for pc in class_plans.bodies[bi].priv_caps {
            if pc.class_id == pf_cls && pc.atom == pf_atom {
                priv_field_cap = Trunc[i32](pc.cap_index)
                break
            }
        }
    }
    pc_src := class_plans.bodies[bi].priv_caps[..]
    pc_copy := try a.Slice[PrivateCapPlan](pc_src.Len())
    for k in 0..pc_src.Len() {
        pc_copy[k] = pc_src[k]
    }
    ords := try OrdinalTables(a, bs)
    return FnLayout(
        params: params,
        locals: locals,
        decl_reg: decl_reg[..],
        reg_decl: ords.regs,
        cell_decl: ords.cells,
        scope_start: scope_start,
        scope_decls: scope_decls,
        decl_index: decl_index,
        caps: caps.descs,
        cap_tdz: caps.tdz,
        cap_const: cap_const,
        cell_base: cell_base,
        cell_tdz: cell_tdz[..],
        this_cap: caps.this_cap,
        args_cap: caps.args_cap,
        new_target_cap: caps.new_target_cap,
        dynenv_cap: caps.dynenv_cap,
        args_reg: args.reg,
        args_decl: args.decl,
        args_cell: args_cell,
        new_target_reg: new_target_reg,
        derived_this_cell: derived_this_cell,
        dynenv_reg: dynenv_reg,
        hole_reg: hole_reg,
        ret_reg: ret_reg,
        completion_reg: completion_reg,
        gen_reg: gen_reg,
        priv_caps: pc_copy[..],
        priv_field_cap: priv_field_cap,
    )
}

// Places every register and cell binding not in a parameter register (BuildLayout): each scope's
// above its parent scope's, plain bindings and cells on two stacks of their own, a scope's cells
// one run. A plain binding gets its register; a cell gets params + 1 + its slot in the cell
// area, which BuildLayout moves above the plain area. Returns the two areas' sizes.
StackLocals(
    a: &Arena,
    bs: &prism.BodyScope,
    scope_start: []u32,
    scope_decls: []u32,
    decl_reg: mut []u32,
    params: u32,
    pos: u32,
): GenError!(plain: u32, cells: u32) {
    ns := bs.scopes.Len()
    plain_top := try a.Slice[u32](ns)
    cell_top := try a.Slice[u32](ns)
    var plain_max: u32 = 0
    var cell_max: u32 = 0
    for s in 0..ns {
        sc := bs.scopes[s]
        var np: u32 = 0
        var nc: u32 = 0
        if sc.parent_scope_id >= 0 {
            p := int(sc.parent_scope_id)
            if p >= s {
                fail GenInternal(pos: pos)
            }
            np = plain_top[p]
            nc = cell_top[p]
        }
        for k in int(scope_start[s])..int(scope_start[s + 1]) {
            d := int(scope_decls[k])
            dec := &bs.decls[d]
            if decl_reg[d] != NoReg || !NeedsLocal(dec) {
                continue
            }
            if dec.storage == prism.BindingStorage.Cell {
                decl_reg[d] = params + 1 + nc
                nc += 1
            } else {
                decl_reg[d] = params + 1 + np
                np += 1
            }
        }
        plain_top[s] = np
        cell_top[s] = nc
        plain_max = if np > plain_max { np } else { plain_max }
        cell_max = if nc > cell_max { nc } else { cell_max }
    }
    return (plain: plain_max, cells: cell_max)
}

// Takes the next hidden local register.
NextLocal(locals: mut u32, params: u32): u32 {
    r := params + 1 + *locals
    *locals += 1
    return r
}

// Whether a declaration takes a local register: every register or cell binding not already
// placed in a parameter register; globals and module bindings live elsewhere.
NeedsLocal(d: &prism.BindingDecl): bool {
    return match d.storage {
        .Register | .CapturedValue | .Cell { true }
        _ { false }
    }
}

// The key of a declaration's (scope, atom) in FnLayout.decl_index.
DeclKey(sid: u32, atom: u32): u64 {
    return (u64(sid) << 32) | u64(atom)
}

// Indexes each (scope, atom)'s first declaration, so a name is found in a scope in O(1).
IndexDecls(a: &Arena, bs: &prism.BodyScope): OutOfMemory!Map[u64, u32] from a {
    var m := Map[u64, u32].New(a)
    for i in 0..bs.decls.Len() {
        d := &bs.decls[i]
        k := DeclKey(d.scope_id, d.name_atom)
        if !m.Has(&k) {
            try m.Set(k, Trunc[u32](i))
        }
    }
    return m
}

// Groups declarations by scope (counting sort, declaration order kept).
BucketDecls(a: &Arena, bs: &prism.BodyScope): GenError!(start: []u32, decls: []u32) from a {
    ns := bs.scopes.Len()
    start := try a.Slice[u32](ns + 1)
    for i in 0..(ns + 1) {
        start[i] = 0
    }
    for d in bs.decls {
        if int(d.scope_id) >= ns {
            fail GenInternal(pos: d.decl_pos)
        }
        start[int(d.scope_id) + 1] += 1
    }
    for i in 0..ns {
        start[i + 1] += start[i]
    }
    fill := try a.Slice[u32](ns)
    for i in 0..ns {
        fill[i] = start[i]
    }
    out := try a.Slice[u32](bs.decls.Len())
    for i in 0..bs.decls.Len() {
        s := int(bs.decls[i].scope_id)
        out[int(fill[s])] = Trunc[u32](i)
        fill[s] += 1
    }
    return (start: start[..], decls: out[..])
}

// A simple parameter list binds formal k in register k + 1 (frame cells 8 to 7+A); a repeated
// name binds the last formal of that name (ECMA-262 10.2.11 step 26). A parameter that is a
// cell keeps its argument in the parameter register and gets a cell register later.
AssignParamRegs(br: &prism.BodyRecord, bs: &prism.BodyScope, index: &Map[u64, u32], decl_reg: mut []u32): GenError!void {
    if !br.has_simple_params || br.params_node == 0 {
        return
    }
    pn := br.nodes[int(br.params_node)]
    for k in 0..int(pn.b) {
        el := br.nodes[int(br.extra[int(pn.a) + k])]
        d := try FindParamDecl(bs, index, el.a, el.pos)
        if bs.decls[d].storage != prism.BindingStorage.Cell {
            decl_reg[d] = Trunc[u32](k) + 1
        }
    }
}

// The parameter declaration named `atom`: scope 0's first declaration of it (O(1) through the
// layout's index), since Prism declares the parameters first and folds a `var` of the same name
// into the parameter's declaration.
FindParamDecl(bs: &prism.BodyScope, index: &Map[u64, u32], atom: u32, pos: u32): GenInternal!int {
    k := DeclKey(0, atom)
    d := index.Get(&k) else {
        fail GenInternal(pos: pos)
    }
    if bs.decls[int(*d)].kind != prism.DeclKind.Param {
        fail GenInternal(pos: pos)
    }
    return int(*d)
}

// Where the `arguments` object goes (10.2.11 step 22): the body's own `var arguments` binding
// if it is a register (the var keeps the object, step 28.f.i.4), else a hidden register, and a
// `var arguments` cell, which InitScope makes holding it; NoReg and -1 without an object.
ArgumentsTarget(bs: &prism.BodyScope, decl_reg: []u32, arguments_atom: u32, locals: mut u32, params: u32): (reg: u32, decl: i32) {
    if bs.args_mode != prism.ArgumentsMode.Mapped && bs.args_mode != prism.ArgumentsMode.Unmapped {
        return (reg: NoReg, decl: -1)
    }
    for i in 0..bs.decls.Len() {
        d := &bs.decls[i]
        if d.name_atom != arguments_atom || d.kind != prism.DeclKind.Var {
            continue
        }
        if d.storage == prism.BindingStorage.Cell {
            return (reg: NextLocal(locals, params), decl: Trunc[i32](i))
        }
        if d.storage == prism.BindingStorage.Register || d.storage == prism.BindingStorage.CapturedValue {
            return (reg: decl_reg[i], decl: -1)
        }
    }
    return (reg: NextLocal(locals, params), decl: -1)
}

// Whether `arguments` needs a cell on the body's `dynenv` chain (args_cell): sloppy code with a
// chain and an arguments object no declaration holds, its own (a non-arrow), or an arrow's
// captured one when the chain starts at the arrow (a chain continued from the parent already
// holds the parent's entry). Strict eval can also read an arguments object.
NeedsArgumentsEntry(br: &prism.BodyRecord, bs: &prism.BodyScope, args_reg: u32, args_decl: i32, caps: &CapturePlan): bool {
    if !bs.uses_dynenv || (args_decl >= 0 && br.has_simple_params) {
        return false
    }
    if !br.kind.IsArrow() {
        return args_reg != NoReg
    }
    return caps.args_cap != NoCap && caps.dynenv_cap == NoCap
}

// Whether a jump may have to unwind a context: the body has a `try`, a `for-of`, a `using`
// declaration, a `with`, or pushes static DynEnv entries (gen_control.mk). One scan of the body's nodes.
MayUnwind(br: &prism.BodyRecord, bs: &prism.BodyScope): bool {
    if bs.uses_dynenv {
        return true
    }
    for n in br.nodes {
        if n.kind == prism.NodeKind.TryStmt || n.kind == prism.NodeKind.ForOfStmt {
            return true
        }
        if n.kind == prism.NodeKind.LexicalDecl && (n.flags & prism.NodeFlagUsing) != 0 {
            return true
        }
    }
    return false
}

// Whether any TDZ binding of the body is a cell (its `NewCell` needs the hole carrier).
HasTdzCell(bs: &prism.BodyScope): bool {
    if bs.this_mode == prism.ThisMode.DerivedCtorCell {
        return true
    }
    for d in bs.decls {
        if d.has_tdz && d.storage == prism.BindingStorage.Cell {
            return true
        }
    }
    return false
}

// Prism numbers register bindings and cells by ordinal (slot_index); these map each ordinal to
// its declaration, so resolutions and children's capture sources translate in O(1).
OrdinalTables(a: &Arena, bs: &prism.BodyScope): OutOfMemory!(regs: []u32, cells: []u32) from a {
    regs := try a.Slice[u32](int(bs.register_count))
    cells := try a.Slice[u32](int(bs.cell_count))
    for i in 0..regs.Len() {
        regs[i] = NoReg
    }
    for i in 0..cells.Len() {
        cells[i] = NoReg
    }
    for i in 0..bs.decls.Len() {
        d := &bs.decls[i]
        match d.storage {
            .Register | .CapturedValue {
                if int(d.slot_index) < regs.Len() {
                    regs[int(d.slot_index)] = Trunc[u32](i)
                }
            }
            .Cell {
                if int(d.slot_index) < cells.Len() {
                    cells[int(d.slot_index)] = Trunc[u32](i)
                }
            }
            _ {}
        }
    }
    return (regs: regs[..], cells: cells[..])
}

// A body's capture descriptors, whether each one's binding has a TDZ, and its synthetic slots.
struct CapturePlan {
    descs: []CaptureDesc
    tdz: []bool
    this_cap: i32
    args_cap: i32
    new_target_cap: i32
    dynenv_cap: i32
}

// Translates Prism's captures through the parent's layout, then appends the
// synthetic ones: `dynenv` from a parent that has a chain, an arrow's lexical `this`, `arguments`,
// and `new.target`, and private-name value captures for classes.
BuildCaptures(
    a: &Arena,
    br: &prism.BodyRecord,
    bs: &prism.BodyScope,
    parent: ?ParentRef,
    need_this: bool,
    isolated_root: bool,
    in_eval_unit: bool,
    class_plans: mut ClassUnitPlan,
    bi: int,
): GenError!CapturePlan from a {
    var out := List[CaptureDesc].New(a)
    var tdz := List[bool].New(a)
    var dynenv_cap := NoCap
    if isolated_root {
        // Isolated root captures only immutable outer `const`/`function`/`class` values by value;
        // `isolated(f)` populates these `CaptureKind.Value` slots at runtime from the original closure.
        for ce in bs.captures {
            if !ce.is_synthetic {
                try out.Push(CaptureDesc(kind: CaptureKind.Value, src_kind: CaptureSrc.ParentReg, index: 0))
                try tdz.Push(false)
            }
        }
        return CapturePlan(descs: out.Done()[..], tdz: tdz.Done()[..], this_cap: NoCap, args_cap: NoCap, new_target_cap: NoCap, dynenv_cap: NoCap)
    }
    if p := parent {
        pl := p.layout
        for ce in bs.captures {
            if ce.is_synthetic {
                // Prism's placeholder for the hidden `dynenv` binding (its only synthetic capture).
                dynenv_cap = Trunc[i32](out.Len())
                try out.Push(try ParentSlot(pl, pl.dynenv_reg, pl.dynenv_cap, br.start_pos))
                try tdz.Push(false)
                continue
            }
            var kind := if ce.by_value { CaptureKind.Value } else { CaptureKind.Cell }
            var force_val_tdz := false
            if ce.src_kind == prism.CaptureSourceKind.ParentCapture && int(ce.src_index) < pl.caps.Len() && pl.caps[int(ce.src_index)].kind == CaptureKind.Value {
                kind = CaptureKind.Value
                force_val_tdz = true
            }
            desc := match ce.src_kind {
                .ParentRegister {
                    CaptureDesc(kind: kind, src_kind: CaptureSrc.ParentReg, index: try OrdinalReg(pl, pl.reg_decl, ce.src_index, br.start_pos))
                }
                .ParentCell {
                    CaptureDesc(kind: kind, src_kind: CaptureSrc.ParentCell, index: try OrdinalReg(pl, pl.cell_decl, ce.src_index, br.start_pos))
                }
                .ParentCapture { CaptureDesc(kind: kind, src_kind: CaptureSrc.ParentCapture, index: ce.src_index) }
            }
            try out.Push(desc)
            try tdz.Push(if force_val_tdz { false } else { try SourceHasTdz(p, ce, br.start_pos) })
        }
        // OCT: Prism adds the `dynenv` capture only to bodies without their own `with` or eval
        // variables; a body nested in a parent that has a chain always continues that chain.
        if dynenv_cap == NoCap && (bs.uses_dynenv || in_eval_unit) && pl.dynenv_reg != NoReg {
            dynenv_cap = Trunc[i32](out.Len())
            try out.Push(try ParentSlot(pl, pl.dynenv_reg, pl.dynenv_cap, br.start_pos))
            try tdz.Push(false)
        }
        var this_cap := NoCap
        var args_cap := NoCap
        var new_target_cap := NoCap
        if br.kind.IsArrow() {
            if need_this || bs.captures_derived_this {
                this_cap = Trunc[i32](out.Len())
                if bs.captures_derived_this {
                    if p.is_arrow {
                        if pl.this_cap < 0 {
                            fail GenInternal(pos: br.start_pos)
                        }
                        try out.Push(CaptureDesc(kind: CaptureKind.Cell, src_kind: CaptureSrc.ParentCapture, index: Trunc[u32](pl.this_cap)))
                    } else if pl.derived_this_cell != NoReg {
                        try out.Push(CaptureDesc(kind: CaptureKind.Cell, src_kind: CaptureSrc.ParentCell, index: pl.derived_this_cell))
                    } else {
                        try out.Push(CaptureDesc(kind: CaptureKind.Value, src_kind: CaptureSrc.ParentReg, index: 0))
                    }
                    try tdz.Push(p.is_arrow || pl.derived_this_cell != NoReg)
                } else {
                    if p.is_arrow {
                        try out.Push(try CaptureOfParent(pl.this_cap, br.start_pos))
                    } else {
                        try out.Push(CaptureDesc(kind: CaptureKind.Value, src_kind: CaptureSrc.ParentReg, index: 0))
                    }
                    try tdz.Push(false)
                }
            }
            if bs.captures_arguments && (pl.args_reg != NoReg || pl.args_cell != NoReg || pl.args_cap != NoCap) {
                args_cap = Trunc[i32](out.Len())
                if !p.is_arrow && pl.args_cell != NoReg {
                    try out.Push(CaptureDesc(kind: CaptureKind.Cell, src_kind: CaptureSrc.ParentCell, index: pl.args_cell))
                } else if p.is_arrow && pl.args_cap != NoCap && int(pl.args_cap) < pl.caps.Len() && pl.caps[int(pl.args_cap)].kind == CaptureKind.Cell {
                    try out.Push(CaptureDesc(kind: CaptureKind.Cell, src_kind: CaptureSrc.ParentCapture, index: Trunc[u32](pl.args_cap)))
                } else {
                    try out.Push(try ParentSlot(pl, pl.args_reg, pl.args_cap, br.start_pos))
                }
                try tdz.Push(false)
            }
            if bs.captures_new_target && (pl.new_target_reg != NoReg || pl.new_target_cap != NoCap) {
                new_target_cap = Trunc[i32](out.Len())
                try out.Push(try ParentSlot(pl, pl.new_target_reg, pl.new_target_cap, br.start_pos))
                try tdz.Push(false)
            }
        }
        // Append private-name value captures for classes enclosing this body.
        bp := mut class_plans.bodies[bi]
        for i in 0..bp.priv_caps.Len() {
            pc := mut bp.priv_caps[i]
            pc.cap_index = Trunc[u32](out.Len())
            if pc.parent_priv_idx >= 0 {
                p_cap := pl.priv_caps[int(pc.parent_priv_idx)].cap_index
                try out.Push(CaptureDesc(kind: CaptureKind.Value, src_kind: CaptureSrc.ParentCapture, index: p_cap))
            } else if int(class_plans.classes[int(pc.class_id)].owner_body_id) == bi {
                try out.Push(CaptureDesc(kind: CaptureKind.Value, src_kind: CaptureSrc.ParentReg, index: 0))
            } else {
                oreg := try FindPrivateOwnerReg(class_plans.classes[..], pc.class_id, pc.atom, br.start_pos)
                try out.Push(CaptureDesc(kind: CaptureKind.Value, src_kind: CaptureSrc.ParentReg, index: oreg))
            }
            try tdz.Push(false)
        }
        return CapturePlan(descs: out.Done()[..], tdz: tdz.Done()[..], this_cap: this_cap, args_cap: args_cap, new_target_cap: new_target_cap, dynenv_cap: dynenv_cap)
    }
    // Root body: append any direct self-class private capture slots (e.g. `[#x in o]()` in top-level class).
    bp := mut class_plans.bodies[bi]
    for i in 0..bp.priv_caps.Len() {
        bp.priv_caps[i].cap_index = Trunc[u32](out.Len())
        if bp.priv_caps[i].class_id == EvalPrivateOwner {
            try out.Push(CaptureDesc(kind: CaptureKind.Value, src_kind: CaptureSrc.ParentCapture, index: Trunc[u32](bp.priv_caps[i].parent_priv_idx)))
        } else {
            try out.Push(CaptureDesc(kind: CaptureKind.Value, src_kind: CaptureSrc.ParentReg, index: 0))
        }
        try tdz.Push(false)
    }
    return CapturePlan(descs: out.Done()[..], tdz: tdz.Done()[..], this_cap: NoCap, args_cap: NoCap, new_target_cap: NoCap, dynenv_cap: NoCap)
}

// Whether the binding Prism's capture `ce` names has a TDZ (let, const, class): the parent's own
// declaration, or the parent's capture it forwards.
SourceHasTdz(p: ParentRef, ce: prism.CaptureEntry, pos: u32): GenInternal!bool {
    pl := p.layout
    return match ce.src_kind {
        .ParentRegister { p.bs.decls[try OrdinalDecl(pl.reg_decl, ce.src_index, pos)].has_tdz }
        .ParentCell { p.bs.decls[try OrdinalDecl(pl.cell_decl, ce.src_index, pos)].has_tdz }
        .ParentCapture {
            if int(ce.src_index) >= pl.cap_tdz.Len() {
                fail GenInternal(pos: pos)
            }
            pl.cap_tdz[int(ce.src_index)]
        }
    }
}

// Whether a declaration of kind `k` makes an immutable binding: `const`, `using`, `await using`, an import, or a named
// function expression's own name (15.2.5 step 3). OCT: the debugger's frame evaluation (the only reader of the flag)
// declares each such binding `const`, so assigning a sloppy function-expression name there throws instead of being
// ignored; either way the binding is never written.
IsImmutableDeclKind(k: prism.DeclKind): bool {
    return k == prism.DeclKind.Const || k == prism.DeclKind.Using || k == prism.DeclKind.AwaitUsing ||
        k == prism.DeclKind.Import || k == prism.DeclKind.FunctionName
}

// Per Prism capture of `bs` (in `bs.captures` order), whether its binding is immutable: the parent's own
// declaration, or the parent capture it forwards. An isolated root's captures copy immutable
// outer values (`04 4`), so each is immutable. Synthetic captures are not names and stay false.
CaptureConstPlan(a: &Arena, bs: &prism.BodyScope, parent: ?ParentRef, isolated_root: bool, pos: u32): GenError![]bool from a {
    out := try a.Slice[bool](bs.captures.Len())
    for i in 0..bs.captures.Len() {
        ce := bs.captures[i]
        out[i] = false
        if ce.is_synthetic {
            continue
        }
        if isolated_root {
            out[i] = true
            continue
        }
        if p := parent {
            pl := p.layout
            out[i] = match ce.src_kind {
                .ParentRegister { IsImmutableDeclKind(p.bs.decls[try OrdinalDecl(pl.reg_decl, ce.src_index, pos)].kind) }
                .ParentCell { IsImmutableDeclKind(p.bs.decls[try OrdinalDecl(pl.cell_decl, ce.src_index, pos)].kind) }
                .ParentCapture { int(ce.src_index) < pl.cap_const.Len() && pl.cap_const[int(ce.src_index)] }
            }
        }
    }
    return out[..]
}

// A value capture of the parent's register `reg`, or of its capture `cap` when it has no register.
ParentSlot(pl: &FnLayout, reg: u32, cap: i32, pos: u32): GenInternal!CaptureDesc {
    if reg != NoReg {
        return CaptureDesc(kind: CaptureKind.Value, src_kind: CaptureSrc.ParentReg, index: reg)
    }
    return try CaptureOfParent(cap, pos)
}

// Forwards the parent's capture slot `cap`.
CaptureOfParent(cap: i32, pos: u32): GenInternal!CaptureDesc {
    if cap < 0 {
        fail GenInternal(pos: pos)
    }
    return CaptureDesc(kind: CaptureKind.Value, src_kind: CaptureSrc.ParentCapture, index: Trunc[u32](cap))
}

// The declaration Prism's ordinal `ord` names in `table` (a layout's reg_decl or cell_decl).
OrdinalDecl(table: []u32, ord: u32, pos: u32): GenInternal!int {
    if int(ord) >= table.Len() || table[int(ord)] == NoReg {
        fail GenInternal(pos: pos)
    }
    return int(table[int(ord)])
}

// The frame register of the declaration Prism's ordinal `ord` names in `table`.
OrdinalReg(pl: &FnLayout, table: []u32, ord: u32, pos: u32): GenInternal!u32 {
    reg := pl.decl_reg[try OrdinalDecl(table, ord, pos)]
    if reg == NoReg {
        fail GenInternal(pos: pos)
    }
    return reg
}

// Per body: the name NamedEvaluation gives it if it is an anonymous function (ECMA-262 8.4.5;
// 13.15.2 step 1.c, 14.3.1.2, 13.2.5.5, 8.6.3), the name it is bound or assigned to or the static
// key it is defined under; NoAtom otherwise (a named function expression's own name is Prism's
// FunctionName declaration, 15.2.5 step 3). One scan of each body's nodes; a computed key's name is given at run time
// instead (SetFunctionName).
InferNames(a: &Arena, unit: &prism.ParseUnit, classes: mut ClassUnitPlan): OutOfMemory![]u32 from a {
    n := unit.bodies.Len()
    names := try a.Slice[u32](n)
    for i in 0..n {
        names[i] = prism.NoAtom
    }
    for b in unit.bodies {
        for node in b.nodes {
            target := NamingTarget(&b, unit, node) else {
                continue
            }
            id := UnwrapParens(&b, target.value)
            f := b.nodes[int(id)]
            if f.kind == prism.NodeKind.ClassExpr || f.kind == prism.NodeKind.ClassDecl {
                // 15.7.14. A class indexes extra in a and ClassPlan in b. Its
                // inferred name is not a lexical binding in the class scope.
                if b.extra[int(f.a)] == prism.NoAtom && int(f.b) < classes.classes.Len() {
                    classes.classes[int(f.b)].name_atom = target.atom
                }
            } else if (IsAnonymousFunction(&b, id) || (f.kind == prism.NodeKind.FunctionDecl && f.b == prism.NoAtom)) && int(f.a) < n {
                names[int(f.a)] = target.atom
            }
        }
    }
    return names[..]
}

// The name and the value of a node that names its value: `x = v` (and `&&=`, `||=`, `??=`,
// 13.15.2 steps 4.a, 5.a, 6.a), `let x = v`, `{x: v}` and `{"x": v}` (13.2.5.4 step 6), and a
// default `x = v` in a pattern.
NamingTarget(br: &prism.BodyRecord, unit: &prism.ParseUnit, node: prism.AstNode): ?(atom: u32, value: u32) {
    match node.kind {
        .ReturnStmt {
            // 15.7.10.1. Prism wraps the initializer in a single return.
            if br.kind == prism.FunctionKind.ClassFieldInit && br.name_atom != prism.NoAtom && node.a != 0 {
                return some((atom: br.name_atom, value: node.a))
            }
        }
        .DeclItem | .AssignPattern {
            t := br.nodes[int(node.a)]
            if node.b != 0 && (t.kind == prism.NodeKind.BindingIdent || t.kind == prism.NodeKind.IdentRef) {
                return some((atom: t.a, value: node.b))
            }
        }
        .AssignExpr {
            ex := int(node.a)
            t := br.nodes[int(br.extra[ex + 1])]
            op := br.extra[ex]
            names := op == prism.AstOpEq || op == AstAndAssign || op == AstOrAssign || op == AstNullishAssign
            if names && t.kind == prism.NodeKind.IdentRef {
                return some((atom: t.a, value: br.extra[ex + 2]))
            }
        }
        .Property {
            // B.3.1: `__proto__: v` and `"__proto__": v` set the prototype and name nothing.
            if !IsProtoLiteralKey(br, unit, node) {
                if atom := StaticKeyOf(unit, br.nodes[int(node.a)], node.flags & prism.NodeFlagComputed != 0) {
                    return some((atom: atom, value: node.b))
                }
            }
        }
        .ExportDefaultDecl {
            def_atom := unit.atoms.Lookup("default")
            if def_atom != prism.NoAtom {
                return some((atom: def_atom, value: node.a))
            }
        }
        _ {}
    }
    return none
}
