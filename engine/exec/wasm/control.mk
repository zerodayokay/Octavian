// O(code_len) structured control-flow target side table (`ControlMap`) for WebAssembly function bodies.
// Built once per function body so `block`, `loop`, `if`, `else`, `end`, `br`, `br_if`, and `br_table`
// execute in O(1) without rescanning bytecode.

import front_wasm = oct_front.wasm

/// Sentinel PC indicating absence of a matching `else` branch.
export const NoControlPc: u32 = 0xFFFF_FFFF

/// Precomputed structured control-flow target record for one `block`, `loop`, or `if` instruction.
export struct ControlEntry {
    /// Block type immediate decoded from the instruction.
    export block_type: front_wasm.BlockType
    /// Byte offset inside the function body immediately following the `blocktype` immediate.
    export body_pc: u32
    /// Byte offset inside the function body immediately following the matching `else` byte, or `NoControlPc`.
    export else_pc: u32
    /// Byte offset inside the function body immediately following the matching `end` byte.
    export end_pc: u32
}

/// O(1) control-target lookup table for one validated WebAssembly function body.
export linear struct ControlMap {
    /// Direct map from instruction byte offset `pc` to index inside `entries` (`-1` if not a block/loop/if).
    export pc_to_entry: HeapList[i32]
    /// Structured control-flow target records in pre-order.
    export entries: HeapList[ControlEntry]
}

impl Free for ControlMap {
    Free(self, a: &Alloc) {
        ControlMap(pc_to_entry, entries) := self
        pc_to_entry.Free(a)
        entries.Free(a)
    }
}

/// Looks up the precomputed `ControlEntry` at instruction byte offset `pc`, or returns `none`.
export ControlMap.EntryAt(&self, pc: int): ?ControlEntry {
    if pc < 0 || pc >= self.pc_to_entry.Len() {
        return none
    }
    idx := self.pc_to_entry[pc]
    if idx < 0 || Cast[int](idx) >= self.entries.Len() {
        return none
    }
    return some(self.entries[Cast[int](idx)])
}

/// Skips a WebAssembly `memarg` immediate (`align`, optional multi-memory `mem_idx`, `offset`).
SkipMemArg(r: mut front_wasm.BinaryReader): front_wasm.WasmDecodeError!void {
    align := try r.ReadU32()
    if (align & 0x40) != 0 {
        _ = try r.ReadU32()
    }
    _ = try r.ReadU32()
}

/// Builds a `ControlMap` for validated function bytecode `code` in a single O(code.Len()) linear pass.
export BuildControlMap(alloc: &Alloc, code: []u8): OutOfMemory!ControlMap from alloc {
    var pc_to_entry := HeapList[i32].New(alloc)
    onerr pc_to_entry.Free(alloc)
    var entries := HeapList[ControlEntry].New(alloc)
    onerr entries.Free(alloc)
    var open := HeapList[i32].New(alloc)
    defer open.Free(alloc)

    try pc_to_entry.Reserve(alloc, code.Len())
    for _ in 0..code.Len() {
        try pc_to_entry.Push(alloc, -1)
    }

    var r := front_wasm.BinaryReader.New(code, 0)
    for !r.IsEof() {
        op_pc := r.pos
        op := r.ReadByte() else {
            break
        }
        match op {
            front_wasm.OpBlock | front_wasm.OpLoop | front_wasm.OpIf {
                bt := r.ReadBlockType(true) else {
                    break
                }
                entry_idx := Trunc[i32](entries.Len())
                try entries.Push(alloc, ControlEntry(
                    block_type: bt,
                    body_pc: Trunc[u32](r.pos),
                    else_pc: NoControlPc,
                    end_pc: Trunc[u32](code.Len()),
                ))
                pc_to_entry[op_pc] = entry_idx
                try open.Push(alloc, entry_idx)
            }
            front_wasm.OpElse {
                if open.Len() > 0 {
                    top_idx := Cast[int](open[open.Len() - 1])
                    entries[top_idx].else_pc = Trunc[u32](r.pos)
                }
            }
            front_wasm.OpEnd {
                if open.Len() > 0 {
                    top_idx := Cast[int](open.Pop() else { -1 })
                    if top_idx >= 0 && top_idx < entries.Len() {
                        entries[top_idx].end_pc = Trunc[u32](r.pos)
                    }
                }
            }
            front_wasm.OpBr | front_wasm.OpBrIf | front_wasm.OpCall | front_wasm.OpReturnCall | front_wasm.OpLocalGet | front_wasm.OpLocalSet | front_wasm.OpLocalTee | front_wasm.OpGlobalGet | front_wasm.OpGlobalSet | front_wasm.OpTableGet | front_wasm.OpTableSet | front_wasm.OpRefFunc {
                _ = r.ReadU32() else {
                    break
                }
            }
            front_wasm.OpBrTable {
                count := r.ReadU32() else {
                    break
                }
                var k: u32 = 0
                for k <= count {
                    _ = r.ReadU32() else {
                        break
                    }
                    k = k +% 1
                }
            }
            front_wasm.OpCallIndirect | front_wasm.OpReturnCallIndirect {
                _ = r.ReadU32() else {
                    break
                }
                _ = r.ReadU32() else {
                    break
                }
            }
            front_wasm.OpSelectTyped {
                n := r.ReadU32() else {
                    break
                }
                _ = r.ReadBytes(n) else {
                    break
                }
            }
            front_wasm.OpMemorySize | front_wasm.OpMemoryGrow {
                _ = r.ReadU32() else {
                    break
                }
            }
            front_wasm.OpI32Const {
                _ = r.ReadI32() else {
                    break
                }
            }
            front_wasm.OpI64Const {
                _ = r.ReadI64() else {
                    break
                }
            }
            front_wasm.OpF32Const {
                _ = r.ReadBytes(4) else {
                    break
                }
            }
            front_wasm.OpF64Const {
                _ = r.ReadBytes(8) else {
                    break
                }
            }
            front_wasm.OpRefNull {
                _ = r.ReadByte() else {
                    break
                }
            }
            front_wasm.OpPrefixFc {
                sub := r.ReadU32() else {
                    break
                }
                if sub == front_wasm.FcMemoryInit || sub == front_wasm.FcMemoryCopy || sub == front_wasm.FcTableInit || sub == front_wasm.FcTableCopy {
                    _ = r.ReadU32() else {
                        break
                    }
                    _ = r.ReadU32() else {
                        break
                    }
                } else if sub == front_wasm.FcDataDrop || sub == front_wasm.FcMemoryFill || sub == front_wasm.FcElemDrop || sub == front_wasm.FcTableGrow || sub == front_wasm.FcTableSize || sub == front_wasm.FcTableFill {
                    _ = r.ReadU32() else {
                        break
                    }
                }
            }
            front_wasm.OpPrefixFd {
                sub := r.ReadU32() else {
                    break
                }
                if sub <= front_wasm.SimdV128Store || sub == front_wasm.SimdV128Load32Zero || sub == front_wasm.SimdV128Load64Zero {
                    SkipMemArg(mut r) else {
                        break
                    }
                } else if sub >= front_wasm.SimdV128Load8Lane && sub <= front_wasm.SimdV128Store64Lane {
                    SkipMemArg(mut r) else {
                        break
                    }
                    _ = r.ReadByte() else {
                        break
                    }
                } else if sub == front_wasm.SimdV128Const || sub == front_wasm.SimdI8x16Shuffle {
                    _ = r.ReadBytes(16) else {
                        break
                    }
                } else if sub >= front_wasm.SimdI8x16ExtractLaneS && sub <= front_wasm.SimdF64x2ReplaceLane {
                    _ = r.ReadByte() else {
                        break
                    }
                }
            }
            _ {
                if op >= front_wasm.OpI32Load && op <= front_wasm.OpI64Store32 {
                    SkipMemArg(mut r) else {
                        break
                    }
                }
            }
        }
    }

    return ControlMap(pc_to_entry: pc_to_entry, entries: entries)
}

/// Copies a `front_wasm.FuncType` onto allocator `alloc`.
export CloneFuncType(alloc: &Alloc, src: &front_wasm.FuncType): OutOfMemory!front_wasm.FuncType from alloc {
    var params := HeapList[front_wasm.ValType].New(alloc)
    onerr params.Free(alloc)
    var results := HeapList[front_wasm.ValType].New(alloc)
    onerr results.Free(alloc)
    try params.Extend(alloc, src.params.Items())
    try results.Extend(alloc, src.results.Items())
    return front_wasm.FuncType(params: params, results: results)
}

/// Copies a slice of `ValType`s into an owned `HeapList[ValType]` on `alloc`.
export CopyValTypes(alloc: &Alloc, src: []front_wasm.ValType): OutOfMemory!HeapList[front_wasm.ValType] from alloc {
    var out := HeapList[front_wasm.ValType].New(alloc)
    onerr out.Free(alloc)
    try out.Extend(alloc, src)
    return out
}

/// Context interface supplying `global.get` and `ref.func` resolution while evaluating constant expressions.
export interface ConstEvalCtx {
    /// Reads global `global_idx` visible during constant-expression evaluation.
    GetConstGlobal(mut self, global_idx: u32): WasmVal
    /// Produces a `funcref` value for `func_idx` during constant-expression evaluation.
    GetConstFuncRef(mut self, func_idx: u32): WasmVal
}

/// Evaluates a WebAssembly constant expression (`ConstExpr`, Core 2.0 + SIMD128 + extended-const)
/// using `ctx` for `global.get` and `ref.func` resolution.
export EvalConstExpr[C: ConstEvalCtx](alloc: &Alloc, ctx: mut C, expr: &front_wasm.ConstExpr): OutOfMemory!WasmVal {
    var stk := HeapList[WasmVal].New(alloc)
    defer stk.Free(alloc)
    for op in expr.ops.Items() {
        match op {
            .I32Const(val) {
                try stk.Push(alloc, WasmVal.I32(val))
            }
            .I64Const(val) {
                try stk.Push(alloc, WasmVal.I64(val))
            }
            .F32Const(bits) {
                try stk.Push(alloc, WasmVal.F32Bits(bits))
            }
            .F64Const(bits) {
                try stk.Push(alloc, WasmVal.F64Bits(bits))
            }
            .V128Const(bytes) {
                try stk.Push(alloc, WasmVal.V128Bytes(bytes))
            }
            .RefNull(ref_type) {
                v := match ref_type {
                    .FuncRef { WasmVal.NullFuncRef() }
                    .ExternRef { WasmVal.NullExternRef() }
                }
                try stk.Push(alloc, v)
            }
            .RefFunc(func_idx) {
                try stk.Push(alloc, ctx.GetConstFuncRef(func_idx))
            }
            .GlobalGet(global_idx) {
                try stk.Push(alloc, ctx.GetConstGlobal(global_idx))
            }
            .I32Add {
                if stk.Len() >= 2 {
                    b := (stk.Pop() else { WasmVal.I32(0) }).AsU32()
                    a := (stk.Pop() else { WasmVal.I32(0) }).AsU32()
                    try stk.Push(alloc, WasmVal.U32(a +% b))
                }
            }
            .I32Sub {
                if stk.Len() >= 2 {
                    b := (stk.Pop() else { WasmVal.I32(0) }).AsU32()
                    a := (stk.Pop() else { WasmVal.I32(0) }).AsU32()
                    try stk.Push(alloc, WasmVal.U32(a -% b))
                }
            }
            .I32Mul {
                if stk.Len() >= 2 {
                    b := (stk.Pop() else { WasmVal.I32(0) }).AsU32()
                    a := (stk.Pop() else { WasmVal.I32(0) }).AsU32()
                    try stk.Push(alloc, WasmVal.U32(a *% b))
                }
            }
            .I64Add {
                if stk.Len() >= 2 {
                    b := (stk.Pop() else { WasmVal.I64(0) }).AsU64()
                    a := (stk.Pop() else { WasmVal.I64(0) }).AsU64()
                    try stk.Push(alloc, WasmVal.U64(a +% b))
                }
            }
            .I64Sub {
                if stk.Len() >= 2 {
                    b := (stk.Pop() else { WasmVal.I64(0) }).AsU64()
                    a := (stk.Pop() else { WasmVal.I64(0) }).AsU64()
                    try stk.Push(alloc, WasmVal.U64(a -% b))
                }
            }
            .I64Mul {
                if stk.Len() >= 2 {
                    b := (stk.Pop() else { WasmVal.I64(0) }).AsU64()
                    a := (stk.Pop() else { WasmVal.I64(0) }).AsU64()
                    try stk.Push(alloc, WasmVal.U64(a *% b))
                }
            }
        }
    }
    if stk.Len() > 0 {
        return stk[stk.Len() - 1]
    }
    return WasmVal.DefaultFor(front_wasm.ValType.I32)
}
