// Tier 0 WebAssembly Core 2.0 + Tail-Call + SIMD128 lockdown & differential-oracle interpreter (`oct_exec.wasm`).
// Pure safe Mk, zero executable memory, O(1) structured control-flow jumps via `ControlMap`,
// and O(1)-stack tail-call reuse for `return_call` and `return_call_indirect`.

import front_wasm = oct_front.wasm

// Structured control-flow label frame on the interpreter's control stack.
struct InterpLabel {
    opcode: u8
    arity: int
    stack_height: int
    target_pc: u32
    end_pc: u32
}

// Interrupt-poll cadence mask (`BI3`: poll every 4,096 executed instructions).
const InterpPollMask: u32 = 4095

// Initializes `locals` for function body `body_idx` from incoming `args` followed by zero-initialized locals.
InitFuncLocals(
    alloc: &Alloc,
    body: &front_wasm.FuncBody,
    args: []WasmVal,
    locals: mut HeapList[WasmVal],
): ?WasmTrap {
    locals.Clear()
    total := args.Len() + Cast[int](body.total_locals)
    locals.Reserve(alloc, total) else {
        return some(WasmTrap.OutOfMemory)
    }
    for a in args {
        locals.Push(alloc, a) else {
            return some(WasmTrap.OutOfMemory)
        }
    }
    for decl in body.locals.Items() {
        def := WasmVal.DefaultFor(decl.val_type)
        var k: u32 = 0
        for k < decl.count {
            locals.Push(alloc, def) else {
                return some(WasmTrap.OutOfMemory)
            }
            k = k +% 1
        }
    }
    return none
}

// Performs a WebAssembly branch to relative label `depth`, rewinding `stk` and `ctrls` in place.
// Returns `some(true)` when branching out of the function root (return), `some(false)` for normal branch.
DoBranch(
    stk: mut HeapList[WasmVal],
    ctrls: mut HeapList[InterpLabel],
    depth: u32,
    r: mut front_wasm.BinaryReader,
): bool {
    if ctrls.Len() == 0 {
        return true
    }
    d := Cast[int](depth)
    target_idx := if d >= ctrls.Len() { 0 } else { ctrls.Len() - 1 - d }
    lbl := ctrls[target_idx]
    arity := lbl.arity
    keep_base := lbl.stack_height
    src_base := stk.Len() - arity
    if src_base > keep_base {
        for i in 0..arity {
            stk[keep_base + i] = stk[src_base + i]
        }
    }
    stk.Truncate(keep_base + arity)
    if lbl.opcode == front_wasm.OpLoop {
        ctrls.Truncate(target_idx + 1)
        r.pos = Cast[int](lbl.target_pc)
        return false
    }
    if target_idx == 0 {
        ctrls.Clear()
        return true
    }
    ctrls.Truncate(target_idx)
    r.pos = Cast[int](lbl.target_pc)
    return false
}

// Copies top `results.Len()` values from `stk` into `results`.
WriteFuncResults(stk: &HeapList[WasmVal], results: mut []WasmVal) {
    rn := results.Len()
    base := if stk.Len() >= rn { stk.Len() - rn } else { 0 }
    for i in 0..rn {
        if base + i < stk.Len() {
            results[i] = stk[base + i]
        }
    }
}

/// Executes defined WebAssembly function `def_idx` (with signature `type_idx`) inside instance `inst_id`
/// against `host`, storing return values into `results`. Supports unbounded same-instance tail calls
/// (`return_call` / `return_call_indirect`) with O(1) Mk call-stack usage and checks `MaxCallDepth` on normal calls.
export ExecDefinedFunc[H: WasmHost](
    alloc: &Alloc,
    host: mut H,
    inst_id: u32,
    mod: &front_wasm.WasmModule,
    cmaps: []ControlMap,
    def_idx: u32,
    type_idx: u32,
    args: []WasmVal,
    results: mut []WasmVal,
    depth: u32,
): ?WasmTrap {
    if depth >= MaxCallDepth {
        return some(WasmTrap.CallStackExhausted)
    }

    var cur_def := def_idx
    var cur_ti := type_idx

    var locals := HeapList[WasmVal].New(alloc)
    defer locals.Free(alloc)
    var stk := HeapList[WasmVal].New(alloc)
    defer stk.Free(alloc)
    var ctrls := HeapList[InterpLabel].New(alloc)
    defer ctrls.Free(alloc)
    var call_args := HeapList[WasmVal].New(alloc)
    defer call_args.Free(alloc)
    var call_res := HeapList[WasmVal].New(alloc)
    defer call_res.Free(alloc)

    if Cast[int](cur_def) >= mod.codes.Len() || Cast[int](cur_def) >= cmaps.Len() || Cast[int](cur_ti) >= mod.types.Len() {
        return some(WasmTrap.Unreachable)
    }
    if trap := InitFuncLocals(alloc, &mod.codes[Cast[int](cur_def)], args, mut locals) {
        return some(trap)
    }

    var steps: u32 = 0

    // Outer trampoline loop enables O(1)-stack tail calls (`return_call` / `return_call_indirect`) within `mod`.
    for {
        body := &mod.codes[Cast[int](cur_def)]
        cmap := &cmaps[Cast[int](cur_def)]
        ft := &mod.types[Cast[int](cur_ti)]
        res_arity := ft.results.Len()
        code := body.code.Items()

        stk.Clear()
        ctrls.Clear()
        ctrls.Push(alloc, InterpLabel(
            opcode: 0x00,
            arity: res_arity,
            stack_height: 0,
            target_pc: Trunc[u32](code.Len()),
            end_pc: Trunc[u32](code.Len()),
        )) else {
            return some(WasmTrap.OutOfMemory)
        }

        var r := front_wasm.BinaryReader.New(code, 0)
        var tail_switch := false

        for !r.IsEof() {
            steps = steps +% 1
            if (steps & InterpPollMask) == 0 && host.PollInterrupt() {
                return some(WasmTrap.Terminated)
            }

            op_pc := r.pos
            op := r.ReadByte() else {
                break
            }

            match op {
                front_wasm.OpUnreachable {
                    return some(WasmTrap.Unreachable)
                }
                front_wasm.OpNop {}
                front_wasm.OpBlock {
                    e := cmap.EntryAt(op_pc) else {
                        return some(WasmTrap.Unreachable)
                    }
                    sig := mod.BlockSig(e.block_type) else {
                        return some(WasmTrap.Unreachable)
                    }
                    sh := stk.Len() - sig.params.Len()
                    ctrls.Push(alloc, InterpLabel(
                        opcode: front_wasm.OpBlock,
                        arity: sig.results.Len(),
                        stack_height: sh,
                        target_pc: e.end_pc,
                        end_pc: e.end_pc,
                    )) else {
                        return some(WasmTrap.OutOfMemory)
                    }
                    r.pos = Cast[int](e.body_pc)
                }
                front_wasm.OpLoop {
                    e := cmap.EntryAt(op_pc) else {
                        return some(WasmTrap.Unreachable)
                    }
                    sig := mod.BlockSig(e.block_type) else {
                        return some(WasmTrap.Unreachable)
                    }
                    sh := stk.Len() - sig.params.Len()
                    ctrls.Push(alloc, InterpLabel(
                        opcode: front_wasm.OpLoop,
                        arity: sig.params.Len(),
                        stack_height: sh,
                        target_pc: e.body_pc,
                        end_pc: e.end_pc,
                    )) else {
                        return some(WasmTrap.OutOfMemory)
                    }
                    r.pos = Cast[int](e.body_pc)
                }
                front_wasm.OpIf {
                    cond := PopVal(mut stk).AsU32()
                    e := cmap.EntryAt(op_pc) else {
                        return some(WasmTrap.Unreachable)
                    }
                    sig := mod.BlockSig(e.block_type) else {
                        return some(WasmTrap.Unreachable)
                    }
                    sh := stk.Len() - sig.params.Len()
                    if cond != 0 {
                        ctrls.Push(alloc, InterpLabel(
                            opcode: front_wasm.OpIf,
                            arity: sig.results.Len(),
                            stack_height: sh,
                            target_pc: e.end_pc,
                            end_pc: e.end_pc,
                        )) else {
                            return some(WasmTrap.OutOfMemory)
                        }
                        r.pos = Cast[int](e.body_pc)
                    } else if e.else_pc != NoControlPc {
                        ctrls.Push(alloc, InterpLabel(
                            opcode: front_wasm.OpElse,
                            arity: sig.results.Len(),
                            stack_height: sh,
                            target_pc: e.end_pc,
                            end_pc: e.end_pc,
                        )) else {
                            return some(WasmTrap.OutOfMemory)
                        }
                        r.pos = Cast[int](e.else_pc)
                    } else {
                        r.pos = Cast[int](e.end_pc)
                    }
                }
                front_wasm.OpElse {
                    top := ctrls.Pop() else {
                        return some(WasmTrap.Unreachable)
                    }
                    r.pos = Cast[int](top.end_pc)
                }
                front_wasm.OpEnd {
                    _ = ctrls.Pop()
                    if ctrls.Len() == 0 {
                        WriteFuncResults(&stk, results)
                        return none
                    }
                }
                front_wasm.OpBr {
                    d := r.ReadU32() else { 0 }
                    if DoBranch(mut stk, mut ctrls, d, mut r) {
                        WriteFuncResults(&stk, results)
                        return none
                    }
                }
                front_wasm.OpBrIf {
                    d := r.ReadU32() else { 0 }
                    cond := PopVal(mut stk).AsU32()
                    if cond != 0 {
                        if DoBranch(mut stk, mut ctrls, d, mut r) {
                            WriteFuncResults(&stk, results)
                            return none
                        }
                    }
                }
                front_wasm.OpBrTable {
                    count := r.ReadU32() else { 0 }
                    idx := PopVal(mut stk).AsU32()
                    var chosen: u32 = 0
                    var k: u32 = 0
                    for k <= count {
                        lbl := r.ReadU32() else { 0 }
                        if k == idx || (k == count && idx >= count) {
                            chosen = lbl
                        }
                        k = k +% 1
                    }
                    if DoBranch(mut stk, mut ctrls, chosen, mut r) {
                        WriteFuncResults(&stk, results)
                        return none
                    }
                }
                front_wasm.OpReturn {
                    root_d := if ctrls.Len() > 0 { Trunc[u32](ctrls.Len() - 1) } else { 0 }
                    _ = DoBranch(mut stk, mut ctrls, root_d, mut r)
                    WriteFuncResults(&stk, results)
                    return none
                }
                front_wasm.OpCall | front_wasm.OpCallIndirect | front_wasm.OpReturnCall | front_wasm.OpReturnCallIndirect {
                    is_tail := op == front_wasm.OpReturnCall || op == front_wasm.OpReturnCallIndirect
                    is_indirect := op == front_wasm.OpCallIndirect || op == front_wasm.OpReturnCallIndirect
                    dispatch := if is_indirect {
                        c_ti := r.ReadU32() else { 0 }
                        tbl_idx := r.ReadU32() else { 0 }
                        elem_idx := PopVal(mut stk).AsU32()
                        host.ResolveIndirectCall(inst_id, tbl_idx, c_ti, elem_idx) else err {
                            return some(err.trap)
                        }
                    } else {
                        func_idx := r.ReadU32() else { 0 }
                        host.ClassifyDirectCall(inst_id, func_idx)
                    }

                    match dispatch {
                        .Invalid {
                            return some(WasmTrap.IndirectCallNull)
                        }
                        .SameInstance(def_idx: c_def, type_idx: c_ti) {
                            c_def_i := Trunc[int](u64(c_def))
                            c_ti_i := Trunc[int](u64(c_ti))
                            if c_def_i >= mod.codes.Len() || c_ti_i >= mod.types.Len() {
                                return some(WasmTrap.Unreachable)
                            }
                            cft := &mod.types[c_ti_i]
                            pn := cft.params.Len()
                            rn := cft.results.Len()
                            call_args.Clear()
                            call_args.Reserve(alloc, pn) else {
                                return some(WasmTrap.OutOfMemory)
                            }
                            base := stk.Len() - pn
                            for i in 0..pn {
                                call_args.Push(alloc, stk[base + i]) else {
                                    return some(WasmTrap.OutOfMemory)
                                }
                            }
                            stk.Truncate(base)
                            if is_tail {
                                if trap := InitFuncLocals(alloc, &mod.codes[Cast[int](c_def)], call_args.Items(), mut locals) {
                                    return some(trap)
                                }
                                cur_def = c_def
                                cur_ti = c_ti
                                tail_switch = true
                                break
                            }
                            call_res.Clear()
                            call_res.Reserve(alloc, rn) else {
                                return some(WasmTrap.OutOfMemory)
                            }
                            for i in 0..rn {
                                call_res.Push(alloc, WasmVal.DefaultFor(cft.results[i])) else {
                                    return some(WasmTrap.OutOfMemory)
                                }
                            }
                            if trap := ExecDefinedFunc(alloc, host, inst_id, mod, cmaps, c_def, c_ti, call_args.Items(), call_res.ItemsMut(), depth +% 1) {
                                return some(trap)
                            }
                            for i in 0..rn {
                                if trap := PushVal(alloc, mut stk, call_res[i]) {
                                    return some(trap)
                                }
                            }
                        }
                        .External(ref_id, param_count, result_count) {
                            pn := Cast[int](param_count)
                            rn := Cast[int](result_count)
                            call_args.Clear()
                            call_args.Reserve(alloc, pn) else {
                                return some(WasmTrap.OutOfMemory)
                            }
                            base := stk.Len() - pn
                            for i in 0..pn {
                                call_args.Push(alloc, stk[base + i]) else {
                                    return some(WasmTrap.OutOfMemory)
                                }
                            }
                            stk.Truncate(base)
                            if is_tail {
                                return host.InvokeExternal(alloc, ref_id, call_args.Items(), results, depth)
                            }
                            call_res.Clear()
                            call_res.Reserve(alloc, rn) else {
                                return some(WasmTrap.OutOfMemory)
                            }
                            for _ in 0..rn {
                                call_res.Push(alloc, WasmVal.I32(0)) else {
                                    return some(WasmTrap.OutOfMemory)
                                }
                            }
                            if trap := host.InvokeExternal(alloc, ref_id, call_args.Items(), call_res.ItemsMut(), depth +% 1) {
                                return some(trap)
                            }
                            for i in 0..rn {
                                if trap := PushVal(alloc, mut stk, call_res[i]) {
                                    return some(trap)
                                }
                            }
                        }
                    }
                }
                front_wasm.OpDrop {
                    _ = PopVal(mut stk)
                }
                front_wasm.OpSelect {
                    cond := PopVal(mut stk).AsU32()
                    v2 := PopVal(mut stk)
                    v1 := PopVal(mut stk)
                    if trap := PushVal(alloc, mut stk, if cond != 0 { v1 } else { v2 }) {
                        return some(trap)
                    }
                }
                front_wasm.OpSelectTyped {
                    n := r.ReadU32() else { 0 }
                    _ = r.ReadBytes(n) else { code[0..0] }
                    cond := PopVal(mut stk).AsU32()
                    v2 := PopVal(mut stk)
                    v1 := PopVal(mut stk)
                    if trap := PushVal(alloc, mut stk, if cond != 0 { v1 } else { v2 }) {
                        return some(trap)
                    }
                }
                front_wasm.OpLocalGet {
                    idx := Trunc[int](u64(r.ReadU32() else { 0 }))
                    v := if idx < locals.Len() { locals[idx] } else { WasmVal.I32(0) }
                    if trap := PushVal(alloc, mut stk, v) {
                        return some(trap)
                    }
                }
                front_wasm.OpLocalSet {
                    idx := Trunc[int](u64(r.ReadU32() else { 0 }))
                    v := PopVal(mut stk)
                    if idx < locals.Len() {
                        locals[idx] = v
                    }
                }
                front_wasm.OpLocalTee {
                    idx := Trunc[int](u64(r.ReadU32() else { 0 }))
                    if stk.Len() > 0 && idx < locals.Len() {
                        locals[idx] = stk[stk.Len() - 1]
                    }
                }
                front_wasm.OpGlobalGet {
                    idx := r.ReadU32() else { 0 }
                    v := host.GlobalGet(inst_id, idx)
                    if trap := PushVal(alloc, mut stk, v) {
                        return some(trap)
                    }
                }
                front_wasm.OpGlobalSet {
                    idx := r.ReadU32() else { 0 }
                    v := PopVal(mut stk)
                    host.GlobalSet(inst_id, idx, v)
                }
                front_wasm.OpTableGet {
                    tbl_idx := r.ReadU32() else { 0 }
                    elem_idx := PopVal(mut stk).AsU32()
                    v := host.TableGet(inst_id, tbl_idx, elem_idx) else {
                        return some(WasmTrap.OutOfBoundsTable)
                    }
                    if trap := PushVal(alloc, mut stk, v) {
                        return some(trap)
                    }
                }
                front_wasm.OpTableSet {
                    tbl_idx := r.ReadU32() else { 0 }
                    val := PopVal(mut stk)
                    elem_idx := PopVal(mut stk).AsU32()
                    if !host.TableSet(inst_id, tbl_idx, elem_idx, val) {
                        return some(WasmTrap.OutOfBoundsTable)
                    }
                }
                front_wasm.OpI32Const {
                    v := r.ReadI32() else { 0 }
                    if trap := PushVal(alloc, mut stk, WasmVal.I32(v)) {
                        return some(trap)
                    }
                }
                front_wasm.OpI64Const {
                    v := r.ReadI64() else { 0 }
                    if trap := PushVal(alloc, mut stk, WasmVal.I64(v)) {
                        return some(trap)
                    }
                }
                front_wasm.OpF32Const {
                    bits := r.ReadF32Bits() else { 0 }
                    if trap := PushVal(alloc, mut stk, WasmVal.F32Bits(bits)) {
                        return some(trap)
                    }
                }
                front_wasm.OpF64Const {
                    bits := r.ReadF64Bits() else { 0 }
                    if trap := PushVal(alloc, mut stk, WasmVal.F64Bits(bits)) {
                        return some(trap)
                    }
                }
                front_wasm.OpRefNull {
                    rt_b := r.ReadByte() else { 0x70 }
                    v := if rt_b == 0x6F { WasmVal.NullExternRef() } else { WasmVal.NullFuncRef() }
                    if trap := PushVal(alloc, mut stk, v) {
                        return some(trap)
                    }
                }
                front_wasm.OpRefIsNull {
                    v := PopVal(mut stk)
                    if trap := PushBool(alloc, mut stk, v.IsNullRef()) {
                        return some(trap)
                    }
                }
                front_wasm.OpRefFunc {
                    func_idx := r.ReadU32() else { 0 }
                    v := host.MakeFuncRef(inst_id, func_idx)
                    if trap := PushVal(alloc, mut stk, v) {
                        return some(trap)
                    }
                }
                front_wasm.OpPrefixFc {
                    if trap := ExecFcOp(alloc, host, inst_id, mut r, mut stk) {
                        return some(trap)
                    }
                }
                front_wasm.OpPrefixFd {
                    if trap := ExecSimdOp(alloc, host, inst_id, mut r, mut stk) {
                        return some(trap)
                    }
                }
                _ {
                    if op >= front_wasm.OpI32Load && op <= front_wasm.OpMemoryGrow {
                        if trap := ExecMemOp(alloc, host, inst_id, op, mut r, mut stk) {
                            return some(trap)
                        }
                    } else if op >= front_wasm.OpI32Eqz && op <= front_wasm.OpI64Extend32S {
                        if trap := ExecNumericOp(alloc, op, mut stk) {
                            return some(trap)
                        }
                    } else {
                        return some(WasmTrap.Unreachable)
                    }
                }
            }
        }

        if !tail_switch {
            WriteFuncResults(&stk, results)
            return none
        }
    }
}
