// Algebraic simplification, reassociation, Granlund-Montgomery magic-multiply unsigned
// division/remainder strength reduction, x86-64 `LeaScale`, and sound non-wrapping
// memory address-mode folding.

import std.math

// Emits magic-multiply strength reduction for `i32.div_u(x, d)` or `i32.rem_u(x, d)` (constant `d >= 3`, non-pow2).
ReduceI32DivRemU(f: mut Func, id: InstId, x: ValId, d: u32, is_rem: bool): WasmIrError!void {
    // Fast path for `d > 2^31`: quotient is simply `x >=u d`.
    if d >= 0x8000_0001 {
        dc_id := try f.InsertInstBefore(id, IrOp.ConstI32, IrType.I32, NoVals, u64(d), 0)
        dc := f.insts[Cast[int](dc_id)].result
        if !is_rem {
            args: [2]ValId = [x, dc]
            try RewriteInstInPlace(f, id, IrOp.I32GeU, InstFlagPure, args[..], 0, 0)
        } else {
            cmp_args: [2]ValId = [x, dc]
            cmp_id := try f.InsertInstBefore(id, IrOp.I32GeU, IrType.I32, cmp_args[..], 0, 0)
            cmp := f.insts[Cast[int](cmp_id)].result
            sub_id := try f.InsertInstBefore(id, IrOp.I32Sub, IrType.I32, cmp_args[..], 0, 0)
            sub := f.insts[Cast[int](sub_id)].result
            sel_args: [3]ValId = [cmp, sub, x]
            try RewriteInstInPlace(f, id, IrOp.Select, InstFlagPure, sel_args[..], 0, 0)
        }
        return
    }

    mg := ComputeMagicDivU32(d)
    mc_id := try f.InsertInstBefore(id, IrOp.ConstI32, IrType.I32, NoVals, u64(mg.magic), 0)
    mc := f.insts[Cast[int](mc_id)].result

    // Build quotient `q` either in-place (for `!is_rem`) or before `id` (for `is_rem`).
    var q_val := NoVal
    if !mg.add_flag {
        mul_args: [2]ValId = [x, mc]
        if mg.shift == 0 && !is_rem {
            try RewriteInstInPlace(f, id, IrOp.I32MulHiU, InstFlagPure, mul_args[..], 0, 0)
            return
        }
        hi_id := try f.InsertInstBefore(id, IrOp.I32MulHiU, IrType.I32, mul_args[..], 0, 0)
        hi := f.insts[Cast[int](hi_id)].result
        if mg.shift == 0 {
            q_val = hi
        } else {
            shc_id := try f.InsertInstBefore(id, IrOp.ConstI32, IrType.I32, NoVals, u64(mg.shift), 0)
            shc := f.insts[Cast[int](shc_id)].result
            sh_args: [2]ValId = [hi, shc]
            if !is_rem {
                try RewriteInstInPlace(f, id, IrOp.I32ShrU, InstFlagPure, sh_args[..], 0, 0)
                return
            }
            q_id := try f.InsertInstBefore(id, IrOp.I32ShrU, IrType.I32, sh_args[..], 0, 0)
            q_val = f.insts[Cast[int](q_id)].result
        }
    } else {
        // `t = mulhu(x, magic); q = (((x - t) >> 1) + t) >> (shift - 1)`.
        mul_args: [2]ValId = [x, mc]
        t_id := try f.InsertInstBefore(id, IrOp.I32MulHiU, IrType.I32, mul_args[..], 0, 0)
        t := f.insts[Cast[int](t_id)].result
        sub_args: [2]ValId = [x, t]
        sub_id := try f.InsertInstBefore(id, IrOp.I32Sub, IrType.I32, sub_args[..], 0, 0)
        sub := f.insts[Cast[int](sub_id)].result
        one_id := try f.InsertInstBefore(id, IrOp.ConstI32, IrType.I32, NoVals, 1, 0)
        one := f.insts[Cast[int](one_id)].result
        half_args: [2]ValId = [sub, one]
        half_id := try f.InsertInstBefore(id, IrOp.I32ShrU, IrType.I32, half_args[..], 0, 0)
        half := f.insts[Cast[int](half_id)].result
        sum_args: [2]ValId = [half, t]
        if mg.shift <= 1 {
            if !is_rem {
                try RewriteInstInPlace(f, id, IrOp.I32Add, InstFlagPure, sum_args[..], 0, 0)
                return
            }
            q_id := try f.InsertInstBefore(id, IrOp.I32Add, IrType.I32, sum_args[..], 0, 0)
            q_val = f.insts[Cast[int](q_id)].result
        } else {
            sum_id := try f.InsertInstBefore(id, IrOp.I32Add, IrType.I32, sum_args[..], 0, 0)
            sum := f.insts[Cast[int](sum_id)].result
            shc_id := try f.InsertInstBefore(id, IrOp.ConstI32, IrType.I32, NoVals, u64(mg.shift - 1), 0)
            shc := f.insts[Cast[int](shc_id)].result
            sh_args: [2]ValId = [sum, shc]
            if !is_rem {
                try RewriteInstInPlace(f, id, IrOp.I32ShrU, InstFlagPure, sh_args[..], 0, 0)
                return
            }
            q_id := try f.InsertInstBefore(id, IrOp.I32ShrU, IrType.I32, sh_args[..], 0, 0)
            q_val = f.insts[Cast[int](q_id)].result
        }
    }

    // Remainder: `x - q * d`.
    dc_id := try f.InsertInstBefore(id, IrOp.ConstI32, IrType.I32, NoVals, u64(d), 0)
    dc := f.insts[Cast[int](dc_id)].result
    qd_args: [2]ValId = [q_val, dc]
    qd_id := try f.InsertInstBefore(id, IrOp.I32Mul, IrType.I32, qd_args[..], 0, 0)
    qd := f.insts[Cast[int](qd_id)].result
    rem_args: [2]ValId = [x, qd]
    try RewriteInstInPlace(f, id, IrOp.I32Sub, InstFlagPure, rem_args[..], 0, 0)
}

// Attempts algebraic simplification, reassociation, strength reduction, and address-mode folding on `id`.
TrySimplifyInst(f: mut Func, id: InstId, opts: OptOptions): WasmIrError!bool {
    inst := f.insts[Cast[int](id)]
    op := inst.op
    res := inst.result
    nargs := Cast[int](inst.args_len)
    aoff := Cast[int](inst.args_off)
    var a0 := NoVal
    var a1 := NoVal
    var a2 := NoVal
    if nargs >= 1 {
        a0 = f.args_pool[aoff]
    }
    if nargs >= 2 {
        a1 = f.args_pool[aoff + 1]
    }
    if nargs >= 3 {
        a2 = f.args_pool[aoff + 2]
    }

    // `Copy(x) -> x`.
    if op == IrOp.Copy && nargs == 1 {
        f.SetAlias(res, a0)
        f.RemoveInst(id)
        return true
    }

    // `Select(cond, a, b)`.
    if op == IrOp.Select && nargs == 3 {
        if c := TryConstI32(&*f, a0) {
            f.SetAlias(res, if c != 0 { a1 } else { a2 })
            f.RemoveInst(id)
            return true
        }
        if a1 == a2 {
            f.SetAlias(res, a1)
            f.RemoveInst(id)
            return true
        }
        di := f.values[Cast[int](a0)].def_inst
        if di != NoInst && (f.insts[Cast[int](di)].flags & InstFlagDead) == 0 {
            d_inst := f.insts[Cast[int](di)]
            // `Select(I32Eqz(inner), t, f) -> Select(inner, f, t)` (eliminates `test + setz + movzx`).
            if d_inst.op == IrOp.I32Eqz && d_inst.args_len == 1 {
                inner := f.args_pool[Cast[int](d_inst.args_off)]
                na: [3]ValId = [inner, a2, a1]
                try RewriteInstInPlace(f, id, IrOp.Select, InstFlagPure, na[..], 0, 0)
                return true
            }
            // `Select(I32Eq(x, 0), t, f) -> Select(x, f, t)` and `Select(I32Ne(x, 0), t, f) -> Select(x, t, f)`.
            if (d_inst.op == IrOp.I32Eq || d_inst.op == IrOp.I32Ne) && d_inst.args_len == 2 {
                doff := Cast[int](d_inst.args_off)
                ca0 := f.args_pool[doff]
                ca1 := f.args_pool[doff + 1]
                var inner := NoVal
                if c1 := TryConstI32(&*f, ca1) {
                    if c1 == 0 {
                        inner = ca0
                    }
                } else if c0 := TryConstI32(&*f, ca0) {
                    if c0 == 0 {
                        inner = ca1
                    }
                }
                if inner != NoVal {
                    na: [3]ValId = if d_inst.op == IrOp.I32Eq { [inner, a2, a1] } else { [inner, a1, a2] }
                    try RewriteInstInPlace(f, id, IrOp.Select, InstFlagPure, na[..], 0, 0)
                    return true
                }
            }
        }
        return false
    }

    // `I32Eqz(cmp(a, b)) -> inverted_cmp(a, b)` (integer comparisons only — NaN breaks float inversion!).
    if op == IrOp.I32Eqz && nargs == 1 {
        di := f.values[Cast[int](a0)].def_inst
        if di != NoInst && (f.insts[Cast[int](di)].flags & InstFlagDead) == 0 {
            if cmp := OpToCmpCC(f.insts[Cast[int](di)].op) {
                inv_op := CmpCCToOp(InvertCmpCC(cmp.cc), cmp.is_i64)
                d_inst := f.insts[Cast[int](di)]
                if d_inst.args_len == 2 {
                    doff := Cast[int](d_inst.args_off)
                    ca0 := f.args_pool[doff]
                    ca1 := f.args_pool[doff + 1]
                    new_args: [2]ValId = [ca0, ca1]
                    try RewriteInstInPlace(f, id, inv_op, InstFlagPure, new_args[..], 0, 0)
                    return true
                }
            }
        }
        return false
    }

    // Sound non-wrapping address-mode folding for scalar loads and stores.
    if opts.enable_addr_fold {
        if load_kind := ScalarLoadToIndexedKind(op) {
            if nargs == 2 {
                if try TryFoldMemAddr(f, id, a0, a1, NoVal, false, load_kind) {
                    return true
                }
            }
        } else if store_kind := ScalarStoreToIndexedKind(op) {
            if nargs == 3 {
                if try TryFoldMemAddr(f, id, a0, a1, a2, true, store_kind) {
                    return true
                }
            }
        }
    }

    if nargs != 2 {
        return false
    }

    // --- I32 algebraic & strength reduction ---
    if op == IrOp.I32Add {
        if c1 := TryConstI32(&*f, a1) {
            if c1 == 0 {
                f.SetAlias(res, a0)
                f.RemoveInst(id)
                return true
            }
            // Reassociate `(x + c0) + c1 -> x + (c0 + c1)` and `(x - c0) + c1 -> x + (c1 - c0)`.
            di0 := f.values[Cast[int](a0)].def_inst
            if di0 != NoInst && (f.insts[Cast[int](di0)].flags & InstFlagDead) == 0 {
                d_inst := f.insts[Cast[int](di0)]
                if (d_inst.op == IrOp.I32Add || d_inst.op == IrOp.I32Sub) && d_inst.args_len == 2 {
                    doff := Cast[int](d_inst.args_off)
                    base_x := f.args_pool[doff]
                    rhs_c0 := f.args_pool[doff + 1]
                    if c0 := TryConstI32(&*f, rhs_c0) {
                        sum := if d_inst.op == IrOp.I32Add { c0 +% c1 } else { c1 -% c0 }
                        if sum == 0 {
                            f.SetAlias(res, base_x)
                            f.RemoveInst(id)
                            return true
                        }
                        nc_id := try f.InsertInstBefore(id, IrOp.ConstI32, IrType.I32, NoVals, u64(sum), 0)
                        nc_v := f.insts[Cast[int](nc_id)].result
                        na: [2]ValId = [base_x, nc_v]
                        try RewriteInstInPlace(f, id, IrOp.I32Add, InstFlagPure, na[..], 0, 0)
                        return true
                    }
                }
            }
        }
        if c0 := TryConstI32(&*f, a0) {
            if c0 == 0 {
                f.SetAlias(res, a1)
                f.RemoveInst(id)
                return true
            }
            // Canonicalize constant to RHS for GVN & reassociation.
            na: [2]ValId = [a1, a0]
            try RewriteInstInPlace(f, id, IrOp.I32Add, InstFlagPure, na[..], 0, 0)
            return true
        }
        // Strength reduction: `base + (idx << k)` -> `I32LeaScale(base, idx, scale=1<<k)` for `k in 1..3`.
        if opts.enable_strength_red {
            di1 := f.values[Cast[int](a1)].def_inst
            if di1 != NoInst && f.insts[Cast[int](di1)].op == IrOp.I32Shl && (f.insts[Cast[int](di1)].flags & InstFlagDead) == 0 {
                s_inst := f.insts[Cast[int](di1)]
                if s_inst.args_len == 2 {
                    soff := Cast[int](s_inst.args_off)
                    idx_v := f.args_pool[soff]
                    sh_v := f.args_pool[soff + 1]
                    if k := TryConstI32(&*f, sh_v) {
                        sh := k & 31
                        if sh >= 1 && sh <= 3 {
                            na: [2]ValId = [a0, idx_v]
                            try RewriteInstInPlace(f, id, IrOp.I32LeaScale, InstFlagPure, na[..], 0, u32(1) << sh)
                            return true
                        }
                    }
                }
            }
        }
        return false
    }
    if op == IrOp.I32Sub {
        if a0 == a1 { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, 0)
            return true }
        if c1 := TryConstI32(&*f, a1) {
            if c1 == 0 { f.SetAlias(res, a0)
                f.RemoveInst(id)
                return true }
            // Reassociate `(x - c0) - c1 -> x - (c0 + c1)` and `(x + c0) - c1 -> x + (c0 - c1)`.
            di0 := f.values[Cast[int](a0)].def_inst
            if di0 != NoInst && (f.insts[Cast[int](di0)].flags & InstFlagDead) == 0 {
                d_inst := f.insts[Cast[int](di0)]
                if (d_inst.op == IrOp.I32Sub || d_inst.op == IrOp.I32Add) && d_inst.args_len == 2 {
                    doff := Cast[int](d_inst.args_off)
                    base_x := f.args_pool[doff]
                    rhs_c0 := f.args_pool[doff + 1]
                    if c0 := TryConstI32(&*f, rhs_c0) {
                        if d_inst.op == IrOp.I32Sub {
                            tot := c0 +% c1
                            if tot == 0 {
                                f.SetAlias(res, base_x)
                                f.RemoveInst(id)
                                return true
                            }
                            nc_id := try f.InsertInstBefore(id, IrOp.ConstI32, IrType.I32, NoVals, u64(tot), 0)
                            na: [2]ValId = [base_x, f.insts[Cast[int](nc_id)].result]
                            try RewriteInstInPlace(f, id, IrOp.I32Sub, InstFlagPure, na[..], 0, 0)
                            return true
                        }
                        diff := c0 -% c1
                        if diff == 0 {
                            f.SetAlias(res, base_x)
                            f.RemoveInst(id)
                            return true
                        }
                        nc_id := try f.InsertInstBefore(id, IrOp.ConstI32, IrType.I32, NoVals, u64(diff), 0)
                        na: [2]ValId = [base_x, f.insts[Cast[int](nc_id)].result]
                        try RewriteInstInPlace(f, id, IrOp.I32Add, InstFlagPure, na[..], 0, 0)
                        return true
                    }
                }
            }
        }
        return false
    }
    if op == IrOp.I32Mul {
        if c0 := TryConstI32(&*f, a0) {
            if c0 == 0 { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, 0)
                return true }
            if c0 == 1 { f.SetAlias(res, a1)
                f.RemoveInst(id)
                return true }
            na: [2]ValId = [a1, a0]
            try RewriteInstInPlace(f, id, IrOp.I32Mul, InstFlagPure, na[..], 0, 0)
            return true
        }
        if c1 := TryConstI32(&*f, a1) {
            if c1 == 0 { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, 0)
                return true }
            if c1 == 1 { f.SetAlias(res, a0)
                f.RemoveInst(id)
                return true }
            if opts.enable_strength_red {
                // `x * 2^k -> x << k`.
                if (c1 & (c1 -% 1)) == 0 {
                    sh := Trunc[u32](math.TrailingZeros32(c1))
                    sc_id := try f.InsertInstBefore(id, IrOp.ConstI32, IrType.I32, NoVals, u64(sh), 0)
                    na: [2]ValId = [a0, f.insts[Cast[int](sc_id)].result]
                    try RewriteInstInPlace(f, id, IrOp.I32Shl, InstFlagPure, na[..], 0, 0)
                    return true
                }
                // `x * 3/5/9 -> I32LeaScale(x, x, scale = 2/4/8, addend = 0)`.
                if c1 == 3 || c1 == 5 || c1 == 9 {
                    na: [2]ValId = [a0, a0]
                    try RewriteInstInPlace(f, id, IrOp.I32LeaScale, InstFlagPure, na[..], 0, c1 - 1)
                    return true
                }
            }
        }
        return false
    }
    if op == IrOp.I32DivU {
        if d := TryConstI32(&*f, a1) {
            if d == 1 { f.SetAlias(res, a0)
                f.RemoveInst(id)
                return true }
            if d > 1 && opts.enable_strength_red {
                if (d & (d -% 1)) == 0 {
                    sh := Trunc[u32](math.TrailingZeros32(d))
                    sc_id := try f.InsertInstBefore(id, IrOp.ConstI32, IrType.I32, NoVals, u64(sh), 0)
                    na: [2]ValId = [a0, f.insts[Cast[int](sc_id)].result]
                    try RewriteInstInPlace(f, id, IrOp.I32ShrU, InstFlagPure, na[..], 0, 0)
                    return true
                }
                try ReduceI32DivRemU(f, id, a0, d, false)
                return true
            }
        }
        return false
    }
    if op == IrOp.I32RemU {
        if d := TryConstI32(&*f, a1) {
            if d == 1 { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, 0)
                return true }
            if d > 1 && opts.enable_strength_red {
                if (d & (d -% 1)) == 0 {
                    mc_id := try f.InsertInstBefore(id, IrOp.ConstI32, IrType.I32, NoVals, u64(d - 1), 0)
                    na: [2]ValId = [a0, f.insts[Cast[int](mc_id)].result]
                    try RewriteInstInPlace(f, id, IrOp.I32And, InstFlagPure, na[..], 0, 0)
                    return true
                }
                try ReduceI32DivRemU(f, id, a0, d, true)
                return true
            }
        }
        return false
    }
    if op == IrOp.I32DivS {
        if d := TryConstI32(&*f, a1) {
            if d == 1 { f.SetAlias(res, a0)
                f.RemoveInst(id)
                return true }
        }
        return false
    }
    if op == IrOp.I32RemS {
        if d := TryConstI32(&*f, a1) {
            if d == 1 || d == 0xFFFF_FFFF { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, 0)
                return true }
        }
        return false
    }
    if op == IrOp.I32And {
        if a0 == a1 { f.SetAlias(res, a0)
            f.RemoveInst(id)
            return true }
        if c1 := TryConstI32(&*f, a1) {
            if c1 == 0 { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, 0)
                return true }
            if c1 == 0xFFFF_FFFF { f.SetAlias(res, a0)
                f.RemoveInst(id)
                return true }
        }
        if c0 := TryConstI32(&*f, a0) {
            if c0 == 0 { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, 0)
                return true }
            if c0 == 0xFFFF_FFFF { f.SetAlias(res, a1)
                f.RemoveInst(id)
                return true }
            if TryConstI32(&*f, a1).IsNone() {
                na: [2]ValId = [a1, a0]
                try RewriteInstInPlace(f, id, IrOp.I32And, InstFlagPure, na[..], 0, 0)
                return true
            }
        }
        if opts.enable_strength_red {
            if try TryFoldBitNotToAndn(f, id, a0, a1, false) {
                return true
            }
        }
        return false
    }
    if op == IrOp.I32Or {
        if a0 == a1 { f.SetAlias(res, a0)
            f.RemoveInst(id)
            return true }
        if c1 := TryConstI32(&*f, a1) {
            if c1 == 0 { f.SetAlias(res, a0)
                f.RemoveInst(id)
                return true }
            if c1 == 0xFFFF_FFFF { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, 0xFFFF_FFFF)
                return true }
        }
        if c0 := TryConstI32(&*f, a0) {
            if c0 == 0 { f.SetAlias(res, a1)
                f.RemoveInst(id)
                return true }
            if c0 == 0xFFFF_FFFF { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, 0xFFFF_FFFF)
                return true }
            if TryConstI32(&*f, a1).IsNone() {
                na: [2]ValId = [a1, a0]
                try RewriteInstInPlace(f, id, IrOp.I32Or, InstFlagPure, na[..], 0, 0)
                return true
            }
        }
        if opts.enable_strength_red {
            if try TryFoldShiftPairToRotr32(f, id, a0, a1) {
                return true
            }
        }
        return false
    }
    if op == IrOp.I32Xor {
        if a0 == a1 { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, 0)
            return true }
        if c1 := TryConstI32(&*f, a1) {
            if c1 == 0 { f.SetAlias(res, a0)
                f.RemoveInst(id)
                return true }
        }
        if c0 := TryConstI32(&*f, a0) {
            if c0 == 0 { f.SetAlias(res, a1)
                f.RemoveInst(id)
                return true }
            if TryConstI32(&*f, a1).IsNone() {
                na: [2]ValId = [a1, a0]
                try RewriteInstInPlace(f, id, IrOp.I32Xor, InstFlagPure, na[..], 0, 0)
                return true
            }
        }
        if opts.enable_strength_red {
            if try TryFoldShiftPairToRotr32(f, id, a0, a1) {
                return true
            }
        }
        return false
    }
    if op == IrOp.I32Andn {
        if a0 == a1 {
            RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, 0)
            return true
        }
        return false
    }
    if op == IrOp.I32Shl || op == IrOp.I32ShrS || op == IrOp.I32ShrU || op == IrOp.I32Rotl || op == IrOp.I32Rotr {
        if c1 := TryConstI32(&*f, a1) {
            if (c1 & 31) == 0 { f.SetAlias(res, a0)
                f.RemoveInst(id)
                return true }
        }
        return false
    }

    // --- I64 algebraic & strength reduction ---
    if op == IrOp.I64Add {
        if c1 := TryConstI64(&*f, a1) {
            if c1 == 0 {
                f.SetAlias(res, a0)
                f.RemoveInst(id)
                return true
            }
            di0 := f.values[Cast[int](a0)].def_inst
            if di0 != NoInst && (f.insts[Cast[int](di0)].flags & InstFlagDead) == 0 {
                d_inst := f.insts[Cast[int](di0)]
                if (d_inst.op == IrOp.I64Add || d_inst.op == IrOp.I64Sub) && d_inst.args_len == 2 {
                    doff := Cast[int](d_inst.args_off)
                    base_x := f.args_pool[doff]
                    rhs_c0 := f.args_pool[doff + 1]
                    if c0 := TryConstI64(&*f, rhs_c0) {
                        sum := if d_inst.op == IrOp.I64Add { c0 +% c1 } else { c1 -% c0 }
                        if sum == 0 {
                            f.SetAlias(res, base_x)
                            f.RemoveInst(id)
                            return true
                        }
                        nc_id := try f.InsertInstBefore(id, IrOp.ConstI64, IrType.I64, NoVals, sum, 0)
                        nc_v := f.insts[Cast[int](nc_id)].result
                        na: [2]ValId = [base_x, nc_v]
                        try RewriteInstInPlace(f, id, IrOp.I64Add, InstFlagPure, na[..], 0, 0)
                        return true
                    }
                }
            }
        }
        if c0 := TryConstI64(&*f, a0) {
            if c0 == 0 { f.SetAlias(res, a1)
                f.RemoveInst(id)
                return true }
            na: [2]ValId = [a1, a0]
            try RewriteInstInPlace(f, id, IrOp.I64Add, InstFlagPure, na[..], 0, 0)
            return true
        }
        return false
    }
    if op == IrOp.I64Sub {
        if a0 == a1 { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, 0)
            return true }
        if c1 := TryConstI64(&*f, a1) {
            if c1 == 0 { f.SetAlias(res, a0)
                f.RemoveInst(id)
                return true }
            di0 := f.values[Cast[int](a0)].def_inst
            if di0 != NoInst && (f.insts[Cast[int](di0)].flags & InstFlagDead) == 0 {
                d_inst := f.insts[Cast[int](di0)]
                if (d_inst.op == IrOp.I64Sub || d_inst.op == IrOp.I64Add) && d_inst.args_len == 2 {
                    doff := Cast[int](d_inst.args_off)
                    base_x := f.args_pool[doff]
                    rhs_c0 := f.args_pool[doff + 1]
                    if c0 := TryConstI64(&*f, rhs_c0) {
                        if d_inst.op == IrOp.I64Sub {
                            tot := c0 +% c1
                            if tot == 0 {
                                f.SetAlias(res, base_x)
                                f.RemoveInst(id)
                                return true
                            }
                            nc_id := try f.InsertInstBefore(id, IrOp.ConstI64, IrType.I64, NoVals, tot, 0)
                            na: [2]ValId = [base_x, f.insts[Cast[int](nc_id)].result]
                            try RewriteInstInPlace(f, id, IrOp.I64Sub, InstFlagPure, na[..], 0, 0)
                            return true
                        }
                        diff := c0 -% c1
                        if diff == 0 {
                            f.SetAlias(res, base_x)
                            f.RemoveInst(id)
                            return true
                        }
                        nc_id := try f.InsertInstBefore(id, IrOp.ConstI64, IrType.I64, NoVals, diff, 0)
                        na: [2]ValId = [base_x, f.insts[Cast[int](nc_id)].result]
                        try RewriteInstInPlace(f, id, IrOp.I64Add, InstFlagPure, na[..], 0, 0)
                        return true
                    }
                }
            }
        }
        return false
    }
    if op == IrOp.I64Mul {
        if c0 := TryConstI64(&*f, a0) {
            if c0 == 0 { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, 0)
                return true }
            if c0 == 1 { f.SetAlias(res, a1)
                f.RemoveInst(id)
                return true }
            na: [2]ValId = [a1, a0]
            try RewriteInstInPlace(f, id, IrOp.I64Mul, InstFlagPure, na[..], 0, 0)
            return true
        }
        if c1 := TryConstI64(&*f, a1) {
            if c1 == 0 { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, 0)
                return true }
            if c1 == 1 { f.SetAlias(res, a0)
                f.RemoveInst(id)
                return true }
            if opts.enable_strength_red {
                if (c1 & (c1 -% 1)) == 0 {
                    sh := Trunc[u64](math.TrailingZeros64(c1))
                    sc_id := try f.InsertInstBefore(id, IrOp.ConstI64, IrType.I64, NoVals, sh, 0)
                    na: [2]ValId = [a0, f.insts[Cast[int](sc_id)].result]
                    try RewriteInstInPlace(f, id, IrOp.I64Shl, InstFlagPure, na[..], 0, 0)
                    return true
                }
                if c1 == 3 || c1 == 5 || c1 == 9 {
                    na: [2]ValId = [a0, a0]
                    try RewriteInstInPlace(f, id, IrOp.I64LeaScale, InstFlagPure, na[..], 0, Trunc[u32](c1 - 1))
                    return true
                }
            }
        }
        return false
    }
    if op == IrOp.I64DivU {
        if d := TryConstI64(&*f, a1) {
            if d == 1 { f.SetAlias(res, a0)
                f.RemoveInst(id)
                return true }
            if d > 1 && opts.enable_strength_red && (d & (d -% 1)) == 0 {
                sh := Trunc[u64](math.TrailingZeros64(d))
                sc_id := try f.InsertInstBefore(id, IrOp.ConstI64, IrType.I64, NoVals, sh, 0)
                na: [2]ValId = [a0, f.insts[Cast[int](sc_id)].result]
                try RewriteInstInPlace(f, id, IrOp.I64ShrU, InstFlagPure, na[..], 0, 0)
                return true
            }
        }
        return false
    }
    if op == IrOp.I64RemU {
        if d := TryConstI64(&*f, a1) {
            if d == 1 { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, 0)
                return true }
            if d > 1 && opts.enable_strength_red && (d & (d -% 1)) == 0 {
                mc_id := try f.InsertInstBefore(id, IrOp.ConstI64, IrType.I64, NoVals, d - 1, 0)
                na: [2]ValId = [a0, f.insts[Cast[int](mc_id)].result]
                try RewriteInstInPlace(f, id, IrOp.I64And, InstFlagPure, na[..], 0, 0)
                return true
            }
        }
        return false
    }
    if op == IrOp.I64And {
        if a0 == a1 { f.SetAlias(res, a0)
            f.RemoveInst(id)
            return true }
        if c1 := TryConstI64(&*f, a1) {
            if c1 == 0 { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, 0)
                return true }
            if c1 == 0xFFFF_FFFF_FFFF_FFFF { f.SetAlias(res, a0)
                f.RemoveInst(id)
                return true }
        }
        if c0 := TryConstI64(&*f, a0) {
            if c0 == 0 { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, 0)
                return true }
            if c0 == 0xFFFF_FFFF_FFFF_FFFF { f.SetAlias(res, a1)
                f.RemoveInst(id)
                return true }
            if TryConstI64(&*f, a1).IsNone() {
                na: [2]ValId = [a1, a0]
                try RewriteInstInPlace(f, id, IrOp.I64And, InstFlagPure, na[..], 0, 0)
                return true
            }
        }
        if opts.enable_strength_red {
            if try TryFoldBitNotToAndn(f, id, a0, a1, true) {
                return true
            }
        }
        return false
    }
    if op == IrOp.I64Or {
        if a0 == a1 { f.SetAlias(res, a0)
            f.RemoveInst(id)
            return true }
        if c1 := TryConstI64(&*f, a1) {
            if c1 == 0 { f.SetAlias(res, a0)
                f.RemoveInst(id)
                return true }
            if c1 == 0xFFFF_FFFF_FFFF_FFFF { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, 0xFFFF_FFFF_FFFF_FFFF)
                return true }
        }
        if c0 := TryConstI64(&*f, a0) {
            if c0 == 0 { f.SetAlias(res, a1)
                f.RemoveInst(id)
                return true }
            if c0 == 0xFFFF_FFFF_FFFF_FFFF { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, 0xFFFF_FFFF_FFFF_FFFF)
                return true }
            if TryConstI64(&*f, a1).IsNone() {
                na: [2]ValId = [a1, a0]
                try RewriteInstInPlace(f, id, IrOp.I64Or, InstFlagPure, na[..], 0, 0)
                return true
            }
        }
        if opts.enable_strength_red {
            if try TryFoldShiftPairToRotr64(f, id, a0, a1) {
                return true
            }
        }
        return false
    }
    if op == IrOp.I64Xor {
        if a0 == a1 { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, 0)
            return true }
        if c1 := TryConstI64(&*f, a1) {
            if c1 == 0 { f.SetAlias(res, a0)
                f.RemoveInst(id)
                return true }
        }
        if c0 := TryConstI64(&*f, a0) {
            if c0 == 0 { f.SetAlias(res, a1)
                f.RemoveInst(id)
                return true }
            if TryConstI64(&*f, a1).IsNone() {
                na: [2]ValId = [a1, a0]
                try RewriteInstInPlace(f, id, IrOp.I64Xor, InstFlagPure, na[..], 0, 0)
                return true
            }
        }
        if opts.enable_strength_red {
            if try TryFoldShiftPairToRotr64(f, id, a0, a1) {
                return true
            }
        }
        return false
    }
    if op == IrOp.I64Andn {
        if a0 == a1 {
            RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, 0)
            return true
        }
        return false
    }
    if op == IrOp.I64Shl || op == IrOp.I64ShrS || op == IrOp.I64ShrU || op == IrOp.I64Rotl || op == IrOp.I64Rotr {
        if c1 := TryConstI64(&*f, a1) {
            if (c1 & 63) == 0 { f.SetAlias(res, a0)
                f.RemoveInst(id)
                return true }
        }
        return false
    }
    return false
}

// Folds `(x ^ -1) & y` or `y & (x ^ -1)` into `I32Andn(x, y)` / `I64Andn(x, y)` for 1-cycle BMI1 `andn`.
TryFoldBitNotToAndn(f: mut Func, id: InstId, a0: ValId, a1: ValId, is_i64: bool): WasmIrError!bool {
    xor_op := if is_i64 { IrOp.I64Xor } else { IrOp.I32Xor }
    andn_op := if is_i64 { IrOp.I64Andn } else { IrOp.I32Andn }
    var cands: [2](inv_cand: ValId, other: ValId) = [(inv_cand: a0, other: a1), (inv_cand: a1, other: a0)]
    for ci in 0..2 {
        iv := cands[ci].inv_cand
        ov := cands[ci].other
        di := f.values[Cast[int](iv)].def_inst
        if di == NoInst {
            continue
        }
        dinst := f.insts[Cast[int](di)]
        if (dinst.flags & InstFlagDead) != 0 || dinst.op != xor_op || dinst.args_len != 2 {
            continue
        }
        x0 := f.args_pool[Cast[int](dinst.args_off)]
        x1 := f.args_pool[Cast[int](dinst.args_off) + 1]
        var base_x := NoVal
        if is_i64 {
            if c := TryConstI64(&*f, x1) {
                if c == 0xFFFF_FFFF_FFFF_FFFF {
                    base_x = x0
                }
            } else if c := TryConstI64(&*f, x0) {
                if c == 0xFFFF_FFFF_FFFF_FFFF {
                    base_x = x1
                }
            }
        } else {
            if c := TryConstI32(&*f, x1) {
                if c == 0xFFFF_FFFF {
                    base_x = x0
                }
            } else if c := TryConstI32(&*f, x0) {
                if c == 0xFFFF_FFFF {
                    base_x = x1
                }
            }
        }
        if base_x != NoVal {
            na: [2]ValId = [base_x, ov]
            try RewriteInstInPlace(f, id, andn_op, InstFlagPure, na[..], 0, 0)
            return true
        }
    }
    return false
}

// Folds `(x >>> k) | (x << (32 - k))` (or `^`, in either operand order) into `I32Rotr(x, k)` for single-cycle BMI2 `rorx`.
TryFoldShiftPairToRotr32(f: mut Func, id: InstId, a0: ValId, a1: ValId): WasmIrError!bool {
    d0 := f.values[Cast[int](a0)].def_inst
    d1 := f.values[Cast[int](a1)].def_inst
    if d0 == NoInst || d1 == NoInst {
        return false
    }
    i0 := f.insts[Cast[int](d0)]
    i1 := f.insts[Cast[int](d1)]
    if (i0.flags & InstFlagDead) != 0 || (i1.flags & InstFlagDead) != 0 || i0.args_len != 2 || i1.args_len != 2 {
        return false
    }
    var shr_inst := i0
    var shl_inst := i1
    if i0.op == IrOp.I32ShrU && i1.op == IrOp.I32Shl {
        // already ordered
    } else if i0.op == IrOp.I32Shl && i1.op == IrOp.I32ShrU {
        shr_inst = i1
        shl_inst = i0
    } else {
        return false
    }
    rx := f.args_pool[Cast[int](shr_inst.args_off)]
    rc := f.args_pool[Cast[int](shr_inst.args_off) + 1]
    lx := f.args_pool[Cast[int](shl_inst.args_off)]
    lc := f.args_pool[Cast[int](shl_inst.args_off) + 1]
    if rx != lx {
        return false
    }
    cr := TryConstI32(&*f, rc) else { return false }
    cl := TryConstI32(&*f, lc) else { return false }
    kr := cr & 31
    kl := cl & 31
    if kr == 0 || kr + kl != 32 {
        return false
    }
    na: [2]ValId = [rx, rc]
    try RewriteInstInPlace(f, id, IrOp.I32Rotr, InstFlagPure, na[..], 0, 0)
    return true
}

// Folds `(x >>> k) | (x << (64 - k))` (or `^`, in either operand order) into `I64Rotr(x, k)` for single-cycle BMI2 `rorx`.
TryFoldShiftPairToRotr64(f: mut Func, id: InstId, a0: ValId, a1: ValId): WasmIrError!bool {
    d0 := f.values[Cast[int](a0)].def_inst
    d1 := f.values[Cast[int](a1)].def_inst
    if d0 == NoInst || d1 == NoInst {
        return false
    }
    i0 := f.insts[Cast[int](d0)]
    i1 := f.insts[Cast[int](d1)]
    if (i0.flags & InstFlagDead) != 0 || (i1.flags & InstFlagDead) != 0 || i0.args_len != 2 || i1.args_len != 2 {
        return false
    }
    var shr_inst := i0
    var shl_inst := i1
    if i0.op == IrOp.I64ShrU && i1.op == IrOp.I64Shl {
        // already ordered
    } else if i0.op == IrOp.I64Shl && i1.op == IrOp.I64ShrU {
        shr_inst = i1
        shl_inst = i0
    } else {
        return false
    }
    rx := f.args_pool[Cast[int](shr_inst.args_off)]
    rc := f.args_pool[Cast[int](shr_inst.args_off) + 1]
    lx := f.args_pool[Cast[int](shl_inst.args_off)]
    lc := f.args_pool[Cast[int](shl_inst.args_off) + 1]
    if rx != lx {
        return false
    }
    cr := TryConstI64(&*f, rc) else { return false }
    cl := TryConstI64(&*f, lc) else { return false }
    kr := cr & 63
    kl := cl & 63
    if kr == 0 || kr + kl != 64 {
        return false
    }
    na: [2]ValId = [rx, rc]
    try RewriteInstInPlace(f, id, IrOp.I64Rotr, InstFlagPure, na[..], 0, 0)
    return true
}

// Folds `Load/Store(mem_base, Add(idx, c), off)` -> `Load/Store(mem_base, idx, off + c)` when `idx + c`
// cannot wrap `u32`, and `Load/Store(mem_base, Shl(idx, k), off)` -> `LoadIndexed/StoreIndexed` when
// `idx << k` cannot wrap `u32`.
TryFoldMemAddr(
    f: mut Func,
    id: InstId,
    mem_base: ValId,
    addr: ValId,
    store_val: ValId,
    is_store: bool,
    indexed_kind: u32,
): WasmIrError!bool {
    di := f.values[Cast[int](addr)].def_inst
    if di == NoInst || (f.insts[Cast[int](di)].flags & InstFlagDead) != 0 {
        return false
    }
    addr_inst := f.insts[Cast[int](di)]
    if addr_inst.args_len != 2 {
        return false
    }
    aoff := Cast[int](addr_inst.args_off)
    aa0 := f.args_pool[aoff]
    aa1 := f.args_pool[aoff + 1]
    cur_op := f.insts[Cast[int](id)].op
    cur_off := f.insts[Cast[int](id)].imm
    cur_flags := f.insts[Cast[int](id)].flags
    cur_imm2 := f.insts[Cast[int](id)].imm2

    if addr_inst.op == IrOp.I32Add {
        if c := TryConstI32(&*f, aa1) {
            base_idx := aa0
            max_idx := KnownMaxU32(&*f, base_idx)
            if max_idx + u64(c) <= 0xFFFF_FFFF && cur_off + u64(c) <= 0xFFFF_FFFF {
                new_off := cur_off + u64(c)
                if is_store {
                    na: [3]ValId = [mem_base, base_idx, store_val]
                    try RewriteInstInPlace(f, id, cur_op, cur_flags, na[..], new_off, cur_imm2)
                } else {
                    na: [2]ValId = [mem_base, base_idx]
                    try RewriteInstInPlace(f, id, cur_op, cur_flags, na[..], new_off, cur_imm2)
                }
                return true
            }
        }
        return false
    }

    if addr_inst.op == IrOp.I32Shl {
        if k := TryConstI32(&*f, aa1) {
            sh := k & 31
            if sh >= 1 && sh <= 3 {
                base_idx := aa0
                max_idx := KnownMaxU32(&*f, base_idx)
                if max_idx <= (u64(0xFFFF_FFFF) >> sh) {
                    mem_idx := UnpackMemIdx(cur_imm2)
                    align := UnpackMemAlign(cur_imm2)
                    new_imm2 := PackIndexedImm2(mem_idx, align, sh, indexed_kind)
                    if is_store {
                        na: [3]ValId = [mem_base, base_idx, store_val]
                        try RewriteInstInPlace(f, id, IrOp.StoreIndexed, cur_flags, na[..], cur_off, new_imm2)
                    } else {
                        na: [2]ValId = [mem_base, base_idx]
                        try RewriteInstInPlace(f, id, IrOp.LoadIndexed, cur_flags, na[..], cur_off, new_imm2)
                    }
                    return true
                }
            }
        }
    }
    return false
}

/// Runs constant folding, algebraic identities, strength reduction, and address-mode folding
/// in reverse post-order across `f`.
export RunFoldAndStrengthRed(f: mut Func, opts: OptOptions): WasmIrError!bool {
    var any_changed := false
    for _ in 0..4 {
        var changed := false
        for ri in 0..f.rpo_order.Len() {
            b := f.rpo_order[ri]
            if f.blocks[Cast[int](b)].dead {
                continue
            }
            var id := f.blocks[Cast[int](b)].first_inst
            for id != NoInst {
                nxt := f.insts[Cast[int](id)].next
                if opts.enable_fold && TryConstantFold(f, id) {
                    changed = true
                } else if try TrySimplifyInst(f, id, opts) {
                    changed = true
                }
                id = nxt
            }
        }
        if !changed {
            break
        }
        f.ApplyAliases()
        any_changed = true
    }
    return any_changed
}
