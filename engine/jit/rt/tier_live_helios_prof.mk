// Why: Prepare widened site feedback profiles, pinned public atom tables, and O(1) generic-op hints before Helios compilation.
// What: Live profiling and cluster-source helpers feeding Helios O1/O2 and OSR compilation.
// How: Propagates statically known string/double register types, widens deopt-failing sites, and collects pinned public atoms.

// Live Helios profile hydration, public-atom collection, and fast-SetGlobal / O(1) ins_pc metadata (`O12B`).

import helios
import helios_ir
import helios_x64
import layout
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cage
import oct_heap.trusted
import oct_object.protector
import oct_object.shape
import tier

// Collects verified J5-admissible public interned string atoms referenced by `rec.consts` (`LdConst` fast path).
CollectPublicAtoms(a: &Arena, env: &runtime.Env, rec: &lumen.CodeRecord): []helios.LowPublicAtom from a {
    var out := List[helios.LowPublicAtom].New(a)
    cl := env.s.Cells()
    for ci in 0..rec.consts.Len() {
        ent := rec.consts.Get(Trunc[u32](ci)) else { continue }
        if ent.tag != lumen.ConstTag.Atom || ent.u32_a == 0 || ent.u32_a == runtime.NoAtom {
            continue
        }
        atom := ent.u32_a
        if (cl.Gc(atom) & cage.GcPublic) == 0 {
            continue
        }
        var dup := false
        for prev in out.Items() {
            if prev.atom_id == atom {
                dup = true
                break
            }
        }
        if !dup {
            out.Push(helios.LowPublicAtom(atom_id: atom, public_index: atom)) else { break }
        }
    }
    return out.Done()[..]
}

// Builds a live `O12A` `LowClusterSource` wired to the active realm, `ShapeSpace`, `RayIcCache`,
// `global_dict`, `script_scope`, and verified `public_atoms` (`O12B`).
BuildLiveLowSource(a: &Arena, env: &runtime.Env, rec: &lumen.CodeRecord): helios.LowClusterSource from a, env {
    var src := helios.LowClusterSource.Empty()
    src.realm_id = env.realm.Id()
    src.shapes = some(env.ss)
    src.ray_ic = some(&env.jobs.ray_ic)
    src.global_dict = some(env.realm.GlobalObject().Dict())
    src.script_scope = some(env.realm.GlobalObject().ScriptScope())
    src.public_atoms = CollectPublicAtoms(a, env, rec)
    return src
}

// Collects non-configurable, writable, non-accessor `Mutable` `SetGlobal` sites for Helios inline fast-path emission
// plus `(op_code, ins_pc, next_pc)` entries (`slot: 0xFFFF_FFFF`) so `HeliosLeafGenericOp` decodes in O(1) (``, `O12B`).
CollectMutableGlobalSets(a: &Arena, env: &runtime.Env, rec: &lumen.CodeRecord): []helios_x64.PipeGlobalSetFast from a {
    var out := List[helios_x64.PipeGlobalSetFast].New(a)
    realm_addr := u64(env.s.agent_cx.realm)
    if realm_addr == 0 {
        return out.Done()[..]
    }
    gd := env.realm.GlobalObject().Dict()
    sc := env.realm.GlobalObject().ScriptScope()
    set_op := u32(ops.OpCode(ops.Op.SetGlobal))
    code_bytes := rec.code.Items()
    var pc: u32 = 0
    for Cast[int](pc) < code_bytes.Len() {
        ins := lumen.DecodeInstruction(code_bytes, pc) else { break }
        next_pc := pc +% ins.len
        var pushed := false
        if ins.op == ops.Op.SetGlobal && ins.operand_count == 3 {
            ci := ins.operands[0].val
            if ci >= 0 && ci < i64(rec.consts.Len()) {
                if ent := rec.consts.Get(Trunc[u32](ci)) {
                    if ent.tag == lumen.ConstTag.Atom && ent.u32_a != 0 {
                        key_atom := ent.u32_a
                        if sc.Lookup(key_atom).IsNone() {
                            if found := gd.Lookup(key_atom) {
                                c := found.cell
                                non_cfg := (c.attrs & shape.AttrConfigurable) == 0
                                writable := (c.attrs & shape.AttrWritable) != 0
                                accessor := (c.attrs & shape.AttrAccessor) != 0
                                if c.state == protector.GlobalCellState.Mutable && non_cfg && writable && !accessor && !c.deleted {
                                    out.Push(helios_x64.PipeGlobalSetFast(
                                        op_code: set_op,
                                        ins_pc: pc,
                                        next_pc: next_pc,
                                        slot: found.slot,
                                        key_atom: key_atom,
                                        realm_addr: realm_addr,
                                    )) else { break }
                                    pushed = true
                                }
                            }
                        }
                    }
                }
            }
        }
        if !pushed {
            out.Push(helios_x64.PipeGlobalSetFast(
                op_code: u32(ops.OpCode(ins.op)),
                ins_pc: pc,
                next_pc: next_pc,
                slot: 0xFFFF_FFFF,
                key_atom: 0,
                realm_addr: 0,
            )) else { break }
        }
        if ins.len == 0 {
            break
        }
        pc = next_pc
    }
    return out.Done()[..]
}

// Builds ledger-aware `SiteProfile`s for `fn_index` (``, `O12B`): consults `ledger.ReadWord(fn_index, pc)`,
// `rec.consts` (`ConstTag.Double`, `ConstTag.Atom`), and per-slot `SlotKind` so float/string/object/IC sites never
// enter permanent `FbInt32` deopt storms while pure integer kernels keep full unboxed Int32 speed!
PrepareHeliosProfiles(a: &Arena, code: &trusted.CodeTable, ledger: &tier.ClusterLedger, fn_index: u32,
    profiles: []helios.SiteProfile): layout.CompileError!(img: trusted.ImageRef, profs: []helios.SiteProfile) from a {
    fn_entry := code.GetFunction(fn_index) else {
        fail layout.CompileError.Verify()
    }
    if fn_entry.Kind() == trusted.CodeKindNative || fn_entry.Kind() == trusted.CodeKindFnWasm {
        fail layout.CompileError.Verify()
    }
    img := code.States().Verified(fn_index) else {
        fail layout.CompileError.Verify()
    }
    img_ref := img.Ref()
    if profiles.Len() > 0 {
        var copy := a.Slice[helios.SiteProfile](profiles.Len()) else {
            fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
        }
        for i, sp in profiles {
            copy[i] = sp
        }
        return (img: img_ref, profs: copy[..])
    }
    rec := lumen.ReadImage(a, img.Bytes()) else {
        fail layout.CompileError.Verify()
    }
    nslots := if rec.slots.Len() == 0 { 1 } else { rec.slots.Len() }
    var p := a.Slice[helios.SiteProfile](nslots) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    var has_double_const := false
    for ci in 0..rec.consts.Len() {
        if ent := rec.consts.Get(Trunc[u32](ci)) {
            if ent.tag == lumen.ConstTag.Double {
                has_double_const = true
                break
            }
        }
    }
    for i in 0..nslots {
        var sp := helios.BuildEmptyProfile()
        if i < rec.slots.Len() {
            sp.types = match rec.slots[i] {
                .Loop { sem.FbNone }
                .Arith | .Compare { if has_double_const { sem.FbInt32 | sem.FbDouble } else { sem.FbInt32 } }
                _ { sem.FbAny }
            }
        } else {
            sp.types = sem.FbAny
        }
        p[i] = sp
    }
    // Hydrate exact per-site ledger bits (`J23`) and widen feedback types for any site that previously deopted!
    // Track statically known string/double registers so `t += "ab"` starts as `FbString` (0 deopts) and an
    // overflowing `Add`/`Sub`/`Mul` immediately widens downstream arithmetic/bitwise consumers in 1 recompile.
    int32_bit := helios.BuildLedgerBit(helios_ir.CheckKind.Int32)
    int_fail_mask := int32_bit |
        helios.BuildLedgerBit(helios_ir.CheckKind.NoOverflow) |
        helios.BuildLedgerBit(helios_ir.CheckKind.NotMinusZero)
    any_fail_mask := helios.BuildLedgerBit(helios_ir.CheckKind.Number) |
        helios.BuildLedgerBit(helios_ir.CheckKind.CaseMiss) |
        helios.BuildLedgerBit(helios_ir.CheckKind.String) |
        helios.BuildLedgerBit(helios_ir.CheckKind.Object)
    var str_regs: [256]bool = [false; 256]
    var dbl_regs: [256]bool = [false; 256]
    code_bytes := rec.code.Items()
    var pc: u32 = 0
    for Cast[int](pc) < code_bytes.Len() {
        ins := lumen.DecodeInstruction(code_bytes, pc) else { break }
        meta := ops.OpMetaOf(ins.op)
        led := ledger.ReadWord(fn_index, pc)
        var input_has_str := false
        var input_has_dbl := false
        var dest_reg := -1
        for oi in 0..int(ins.operand_count) {
            if ins.operands[oi].kind != sem.OperandKind.Reg {
                continue
            }
            r := int(ins.operands[oi].val)
            is_write := (meta.write_mask & (u8(1) << Trunc[u8](oi))) != 0
            if is_write {
                if dest_reg < 0 {
                    dest_reg = r
                }
            } else if r >= 0 && r < 256 {
                if str_regs[r] {
                    input_has_str = true
                }
                if dbl_regs[r] {
                    input_has_dbl = true
                }
            }
        }
        for oi in 0..int(ins.operand_count) {
            if ins.operands[oi].kind != sem.OperandKind.Slot {
                continue
            }
            slot := int(ins.operands[oi].val)
            if slot < 0 || slot >= p.Len() || slot >= rec.slots.Len() {
                continue
            }
            p[slot].ledger = p[slot].ledger | led
            sk := rec.slots[slot]
            if sk == sem.SlotKind.Arith {
                if (p[slot].ledger & any_fail_mask) != 0 {
                    p[slot].types = sem.FbInt32 | sem.FbDouble | sem.FbString | sem.FbAny
                } else if ins.op == ops.Op.Add && (p[slot].ledger & int32_bit) != 0 {
                    p[slot].types = sem.FbInt32 | sem.FbDouble | sem.FbString | sem.FbAny
                } else if ins.op == ops.Op.Add && input_has_str {
                    p[slot].types = sem.FbString
                } else if (p[slot].ledger & int_fail_mask) != 0 || has_double_const || input_has_dbl || ins.op == ops.Op.Div {
                    p[slot].types = sem.FbInt32 | sem.FbDouble
                } else {
                    p[slot].types = sem.FbInt32
                }
            } else if sk == sem.SlotKind.Compare {
                is_eq := ins.op == ops.Op.StrictEq || ins.op == ops.Op.StrictNe || ins.op == ops.Op.Eq || ins.op == ops.Op.Ne
                if (p[slot].ledger & any_fail_mask) != 0 || (is_eq && (p[slot].ledger & int_fail_mask) != 0) {
                    p[slot].types = sem.FbInt32 | sem.FbDouble | sem.FbBool | sem.FbString | sem.FbAny
                } else if (p[slot].ledger & int_fail_mask) != 0 || has_double_const || input_has_dbl {
                    p[slot].types = sem.FbInt32 | sem.FbDouble
                } else if input_has_str {
                    p[slot].types = sem.FbString | sem.FbAny
                } else {
                    p[slot].types = sem.FbInt32
                }
            }
        }
        if dest_reg >= 0 && dest_reg < 256 {
            match ins.op {
                ops.Op.LdConst {
                    var is_s := false
                    var is_d := false
                    if ins.operand_count >= 2 {
                        ci := ins.operands[1].val
                        if ci >= 0 && ci < i64(rec.consts.Len()) {
                            if ent := rec.consts.Get(Trunc[u32](ci)) {
                                is_s = ent.tag == lumen.ConstTag.Atom
                                is_d = ent.tag == lumen.ConstTag.Double
                            }
                        }
                    }
                    str_regs[dest_reg] = is_s
                    dbl_regs[dest_reg] = is_d
                }
                ops.Op.Mov {
                    str_regs[dest_reg] = input_has_str
                    dbl_regs[dest_reg] = input_has_dbl
                }
                ops.Op.Add {
                    str_regs[dest_reg] = input_has_str
                    dbl_regs[dest_reg] = !input_has_str && ((led & int_fail_mask) != 0 || input_has_dbl)
                }
                ops.Op.Sub | ops.Op.Mul | ops.Op.Div | ops.Op.Mod | ops.Op.Exp | ops.Op.Neg | ops.Op.Inc | ops.Op.Dec {
                    str_regs[dest_reg] = false
                    dbl_regs[dest_reg] = (led & int_fail_mask) != 0 || input_has_dbl || ins.op == ops.Op.Div
                }
                _ {
                    str_regs[dest_reg] = false
                    dbl_regs[dest_reg] = false
                }
            }
        }
        if ins.len == 0 {
            break
        }
        pc = pc +% Trunc[u32](ins.len)
    }
    return (img: img_ref, profs: p[..])
}
