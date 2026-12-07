// Streaming WebAssembly Core 2.0 + SIMD128 binary section decoder (Section 5.5).
// Strictly panic-free (G1): validates header, section order, exact section sizes,
// LEB128 bounds, RFC 3629 UTF-8 names, locals caps, and section-count invariants.

// Maps a non-custom Wasm section ID (1..12) to its canonical rank in Core 2.0 (Section 5.5.16).
// DataCount (id 12) sits strictly between Element (id 9) and Code (id 10).
SectionOrderRank(sec_id: u8): ?int {
    return match sec_id {
        1 { some(1) }
        2 { some(2) }
        3 { some(3) }
        4 { some(4) }
        5 { some(5) }
        6 { some(6) }
        7 { some(7) }
        8 { some(8) }
        9 { some(9) }
        12 { some(10) }
        10 { some(11) }
        11 { some(12) }
        _ { none }
    }
}

// Allocates an owned HeapText copy of a validated UTF-8 string slice.
CopyHeapText(alloc: &Alloc, s: str): OutOfMemory!HeapText from alloc {
    var t := HeapText.New(alloc)
    onerr t.Free(alloc)
    try t.Set(alloc, s)
    return t
}

// Allocates an owned HeapList[u8] copy of a byte slice.
CopyHeapBytes(alloc: &Alloc, src: []u8): OutOfMemory!HeapList[u8] from alloc {
    var out := HeapList[u8].New(alloc)
    onerr out.Free(alloc)
    try out.Extend(alloc, src)
    return out
}

// Creates an empty ConstExpr for non-active element/data segments.
EmptyConstExpr(alloc: &Alloc, offset: u32): ConstExpr from alloc {
    return ConstExpr(ops: HeapList[ConstOp].New(alloc), offset: offset)
}

// Decodes a Wasm Limits structure (Section 5.3.6).
DecodeLimits(r: mut BinaryReader): WasmDecodeError!Limits {
    off := r.Offset()
    flags := try r.ReadByte()
    if flags == 0x00 {
        min := try r.ReadU32()
        return Limits(min: min, max: none)
    }
    if flags == 0x01 {
        min := try r.ReadU32()
        max := try r.ReadU32()
        return Limits(min: min, max: some(max))
    }
    fail WasmDecodeError(offset: off, message: "malformed limits flag")
}

// Decodes a TableType (Section 5.3.8).
DecodeTableType(r: mut BinaryReader): WasmDecodeError!TableType {
    et := try r.ReadRefType()
    lim := try DecodeLimits(r)
    return TableType(elem_type: et, limits: lim)
}

// Decodes a MemType (Section 5.3.7).
DecodeMemType(r: mut BinaryReader): WasmDecodeError!MemType {
    lim := try DecodeLimits(r)
    return MemType(limits: lim)
}

// Decodes a GlobalType (Section 5.3.9).
DecodeGlobalType(r: mut BinaryReader, allow_simd: bool): WasmDecodeError!GlobalType {
    vt := try r.ReadValType(allow_simd)
    off := r.Offset()
    mut_byte := try r.ReadByte()
    if mut_byte == 0x00 {
        return GlobalType(val_type: vt, mutable: false)
    }
    if mut_byte == 0x01 {
        return GlobalType(val_type: vt, mutable: true)
    }
    fail WasmDecodeError(offset: off, message: "malformed mutability")
}

// Decodes a constant expression terminated by `0x0B` (`end`), enforcing Core 2.0 + SIMD128 + extended-const.
DecodeConstExpr(alloc: &Alloc, r: mut BinaryReader, opts: ValidateOptions): WasmError!ConstExpr from alloc {
    expr_off := r.Offset()
    var ops := HeapList[ConstOp].New(alloc)
    onerr ops.Free(alloc)
    for {
        op_off := r.Offset()
        op := try r.ReadByte()
        if op == OpEnd {
            return ConstExpr(ops: ops, offset: expr_off)
        }
        if ops.Len() >= MaxConstExprOps {
            fail WasmValidateError(offset: op_off, message: "constant expression too long")
        }
        if op == OpI32Const {
            v := try r.ReadI32()
            try ops.Push(alloc, ConstOp.I32Const(val: v))
        } else if op == OpI64Const {
            v := try r.ReadI64()
            try ops.Push(alloc, ConstOp.I64Const(val: v))
        } else if op == OpF32Const {
            bits := try r.ReadF32Bits()
            try ops.Push(alloc, ConstOp.F32Const(bits: bits))
        } else if op == OpF64Const {
            bits := try r.ReadF64Bits()
            try ops.Push(alloc, ConstOp.F64Const(bits: bits))
        } else if op == OpRefNull {
            rt := try r.ReadRefType()
            try ops.Push(alloc, ConstOp.RefNull(ref_type: rt))
        } else if op == OpRefFunc {
            fidx := try r.ReadU32()
            try ops.Push(alloc, ConstOp.RefFunc(func_idx: fidx))
        } else if op == OpGlobalGet {
            gidx := try r.ReadU32()
            try ops.Push(alloc, ConstOp.GlobalGet(global_idx: gidx))
        } else if op == OpPrefixFd {
            sub := try r.ReadU32()
            if sub != SimdV128Const {
                fail WasmValidateError(offset: op_off, message: "constant expression required")
            }
            if !opts.simd128 {
                fail WasmValidateError(offset: op_off, message: "SIMD instructions not enabled")
            }
            bs := try r.ReadV128()
            try ops.Push(alloc, ConstOp.V128Const(bytes: bs))
        } else if op == OpI32Add || op == OpI32Sub || op == OpI32Mul || op == OpI64Add || op == OpI64Sub || op == OpI64Mul {
            if !opts.extended_const {
                fail WasmValidateError(offset: op_off, message: "constant expression required")
            }
            cop := match op {
                OpI32Add { ConstOp.I32Add }
                OpI32Sub { ConstOp.I32Sub }
                OpI32Mul { ConstOp.I32Mul }
                OpI64Add { ConstOp.I64Add }
                OpI64Sub { ConstOp.I64Sub }
                _ { ConstOp.I64Mul }
            }
            try ops.Push(alloc, cop)
        } else {
            fail WasmValidateError(offset: op_off, message: "constant expression required")
        }
    }
}

// Decodes a Custom section (id 0).
DecodeCustomSection(
    alloc: &Alloc into m,
    r: mut BinaryReader,
    sec_off: u32,
    m: mut WasmModule,
): WasmError!void {
    if Cast[u32](m.custom_sections.Len()) >= MaxCustomSections {
        fail WasmDecodeError(offset: sec_off, message: "too many custom sections")
    }
    name_str := try r.ReadName()
    var name := try CopyHeapText(alloc, name_str)
    onerr name.Free(alloc)
    rem := r.Remaining()
    payload_slice := try r.ReadBytes(Trunc[u32](rem))
    var data := try CopyHeapBytes(alloc, payload_slice)
    onerr data.Free(alloc)
    var cs := CustomSection(name: name, data: data, offset: sec_off)
    onerr cs.Free(alloc)
    try m.custom_sections.Push(alloc, cs)
}

// Decodes the Type section (id 1).
DecodeTypeSection(
    alloc: &Alloc into m,
    r: mut BinaryReader,
    opts: ValidateOptions,
    m: mut WasmModule,
): WasmError!void {
    cnt_off := r.Offset()
    count := try r.ReadU32()
    if count > MaxTypes {
        fail WasmDecodeError(offset: cnt_off, message: "too many types")
    }
    if Cast[u64](count) > Cast[u64](r.Remaining()) {
        fail WasmDecodeError(offset: cnt_off, message: "unexpected end")
    }
    for _ in 0..int(count) {
        tag_off := r.Offset()
        tag := try r.ReadByte()
        if tag != 0x60 {
            fail WasmDecodeError(offset: tag_off, message: "malformed functype")
        }
        p_off := r.Offset()
        p_count := try r.ReadU32()
        if p_count > MaxFuncParams {
            fail WasmDecodeError(offset: p_off, message: "too many function parameters")
        }
        if Cast[u64](p_count) > Cast[u64](r.Remaining()) {
            fail WasmDecodeError(offset: p_off, message: "unexpected end")
        }
        var params := HeapList[ValType].New(alloc)
        onerr params.Free(alloc)
        for _ in 0..int(p_count) {
            vt := try r.ReadValType(opts.simd128)
            try params.Push(alloc, vt)
        }
        r_off := r.Offset()
        r_count := try r.ReadU32()
        if r_count > MaxFuncResults {
            fail WasmDecodeError(offset: r_off, message: "too many function results")
        }
        if Cast[u64](r_count) > Cast[u64](r.Remaining()) {
            fail WasmDecodeError(offset: r_off, message: "unexpected end")
        }
        var results := HeapList[ValType].New(alloc)
        onerr results.Free(alloc)
        for _ in 0..int(r_count) {
            vt := try r.ReadValType(opts.simd128)
            try results.Push(alloc, vt)
        }
        var ft := FuncType(params: params, results: results)
        onerr ft.Free(alloc)
        try m.types.Push(alloc, ft)
    }
}

// Decodes the Import section (id 2).
DecodeImportSection(
    alloc: &Alloc into m,
    r: mut BinaryReader,
    opts: ValidateOptions,
    m: mut WasmModule,
): WasmError!void {
    cnt_off := r.Offset()
    count := try r.ReadU32()
    if count > MaxImports {
        fail WasmDecodeError(offset: cnt_off, message: "too many imports")
    }
    if Cast[u64](count) > Cast[u64](r.Remaining()) {
        fail WasmDecodeError(offset: cnt_off, message: "unexpected end")
    }
    for _ in 0..int(count) {
        imp_off := r.Offset()
        mod_str := try r.ReadName()
        var mod_name := try CopyHeapText(alloc, mod_str)
        onerr mod_name.Free(alloc)
        ent_str := try r.ReadName()
        var ent_name := try CopyHeapText(alloc, ent_str)
        onerr ent_name.Free(alloc)
        kind_off := r.Offset()
        kind := try r.ReadByte()
        if kind == 0x00 {
            if m.num_imported_funcs >= MaxFuncs {
                fail WasmDecodeError(offset: kind_off, message: "too many functions")
            }
            type_idx := try r.ReadU32()
            try m.imported_func_types.Push(alloc, type_idx)
            m.num_imported_funcs += 1
            var imp := Import(
                module_name: mod_name,
                name: ent_name,
                desc: ImportDesc.Func(type_idx: type_idx),
                offset: imp_off,
            )
            onerr imp.Free(alloc)
            try m.imports.Push(alloc, imp)
        } else if kind == 0x01 {
            if m.num_imported_tables >= MaxTables {
                fail WasmDecodeError(offset: kind_off, message: "too many tables")
            }
            tt := try DecodeTableType(r)
            try m.imported_tables.Push(alloc, tt)
            m.num_imported_tables += 1
            var imp := Import(
                module_name: mod_name,
                name: ent_name,
                desc: ImportDesc.Table(table: tt),
                offset: imp_off,
            )
            onerr imp.Free(alloc)
            try m.imports.Push(alloc, imp)
        } else if kind == 0x02 {
            if m.num_imported_memories >= MaxMemories {
                fail WasmDecodeError(offset: kind_off, message: "too many memories")
            }
            mt := try DecodeMemType(r)
            try m.imported_memories.Push(alloc, mt)
            m.num_imported_memories += 1
            var imp := Import(
                module_name: mod_name,
                name: ent_name,
                desc: ImportDesc.Memory(mem: mt),
                offset: imp_off,
            )
            onerr imp.Free(alloc)
            try m.imports.Push(alloc, imp)
        } else if kind == 0x03 {
            if m.num_imported_globals >= MaxGlobals {
                fail WasmDecodeError(offset: kind_off, message: "too many globals")
            }
            gt := try DecodeGlobalType(r, opts.simd128)
            try m.imported_globals.Push(alloc, gt)
            m.num_imported_globals += 1
            var imp := Import(
                module_name: mod_name,
                name: ent_name,
                desc: ImportDesc.Global(global: gt),
                offset: imp_off,
            )
            onerr imp.Free(alloc)
            try m.imports.Push(alloc, imp)
        } else {
            fail WasmDecodeError(offset: kind_off, message: "malformed import kind")
        }
    }
}

// Decodes the Function section (id 3).
DecodeFunctionSection(alloc: &Alloc into m, r: mut BinaryReader, m: mut WasmModule): WasmError!void {
    cnt_off := r.Offset()
    count := try r.ReadU32()
    if Cast[u64](m.num_imported_funcs) + Cast[u64](count) > Cast[u64](MaxFuncs) {
        fail WasmDecodeError(offset: cnt_off, message: "too many functions")
    }
    if Cast[u64](count) > Cast[u64](r.Remaining()) {
        fail WasmDecodeError(offset: cnt_off, message: "unexpected end")
    }
    for _ in 0..int(count) {
        tidx := try r.ReadU32()
        try m.func_type_indices.Push(alloc, tidx)
    }
}

// Decodes the Table section (id 4).
DecodeTableSection(alloc: &Alloc into m, r: mut BinaryReader, m: mut WasmModule): WasmError!void {
    cnt_off := r.Offset()
    count := try r.ReadU32()
    if Cast[u64](m.num_imported_tables) + Cast[u64](count) > Cast[u64](MaxTables) {
        fail WasmDecodeError(offset: cnt_off, message: "too many tables")
    }
    if Cast[u64](count) > Cast[u64](r.Remaining()) {
        fail WasmDecodeError(offset: cnt_off, message: "unexpected end")
    }
    for _ in 0..int(count) {
        tt := try DecodeTableType(r)
        try m.tables.Push(alloc, tt)
    }
}

// Decodes the Memory section (id 5).
DecodeMemorySection(alloc: &Alloc into m, r: mut BinaryReader, m: mut WasmModule): WasmError!void {
    cnt_off := r.Offset()
    count := try r.ReadU32()
    if Cast[u64](m.num_imported_memories) + Cast[u64](count) > Cast[u64](MaxMemories) {
        fail WasmDecodeError(offset: cnt_off, message: "too many memories")
    }
    if Cast[u64](count) > Cast[u64](r.Remaining()) {
        fail WasmDecodeError(offset: cnt_off, message: "unexpected end")
    }
    for _ in 0..int(count) {
        mt := try DecodeMemType(r)
        try m.memories.Push(alloc, mt)
    }
}

// Decodes the Global section (id 6).
DecodeGlobalSection(
    alloc: &Alloc into m,
    r: mut BinaryReader,
    opts: ValidateOptions,
    m: mut WasmModule,
): WasmError!void {
    cnt_off := r.Offset()
    count := try r.ReadU32()
    if Cast[u64](m.num_imported_globals) + Cast[u64](count) > Cast[u64](MaxGlobals) {
        fail WasmDecodeError(offset: cnt_off, message: "too many globals")
    }
    if Cast[u64](count) > Cast[u64](r.Remaining()) {
        fail WasmDecodeError(offset: cnt_off, message: "unexpected end")
    }
    for _ in 0..int(count) {
        g_off := r.Offset()
        gt := try DecodeGlobalType(r, opts.simd128)
        var init := try DecodeConstExpr(alloc, r, opts)
        onerr init.Free(alloc)
        var gd := GlobalDef(global_type: gt, init: init, offset: g_off)
        onerr gd.Free(alloc)
        try m.globals.Push(alloc, gd)
    }
}

// Decodes the Export section (id 7).
DecodeExportSection(alloc: &Alloc into m, r: mut BinaryReader, m: mut WasmModule): WasmError!void {
    cnt_off := r.Offset()
    count := try r.ReadU32()
    if count > MaxExports {
        fail WasmDecodeError(offset: cnt_off, message: "too many exports")
    }
    if Cast[u64](count) > Cast[u64](r.Remaining()) {
        fail WasmDecodeError(offset: cnt_off, message: "unexpected end")
    }
    for _ in 0..int(count) {
        exp_off := r.Offset()
        name_str := try r.ReadName()
        var name := try CopyHeapText(alloc, name_str)
        onerr name.Free(alloc)
        kind_off := r.Offset()
        kind_b := try r.ReadByte()
        kind := match kind_b {
            0x00 { ExportKind.Func }
            0x01 { ExportKind.Table }
            0x02 { ExportKind.Memory }
            0x03 { ExportKind.Global }
            _ { fail WasmDecodeError(offset: kind_off, message: "malformed export kind") }
        }
        idx := try r.ReadU32()
        var ex := Export(name: name, kind: kind, index: idx, offset: exp_off)
        onerr ex.Free(alloc)
        try m.exports.Push(alloc, ex)
    }
}

// Decodes a vector of `funcidx` entries in an Element segment (flags 0..3), normalized into `RefFunc` ConstExprs.
DecodeElemFuncIdxVec(alloc: &Alloc, r: mut BinaryReader): WasmError!HeapList[ConstExpr] from alloc {
    cnt_off := r.Offset()
    count := try r.ReadU32()
    if Cast[u64](count) > Cast[u64](r.Remaining()) {
        fail WasmDecodeError(offset: cnt_off, message: "unexpected end")
    }
    var out := HeapList[ConstExpr].New(alloc)
    onerr out.Free(alloc)
    for _ in 0..int(count) {
        item_off := r.Offset()
        fidx := try r.ReadU32()
        var ops := HeapList[ConstOp].New(alloc)
        onerr ops.Free(alloc)
        try ops.Push(alloc, ConstOp.RefFunc(func_idx: fidx))
        var ce := ConstExpr(ops: ops, offset: item_off)
        onerr ce.Free(alloc)
        try out.Push(alloc, ce)
    }
    return out
}

// Decodes a vector of `expr` entries in an Element segment (flags 4..7).
DecodeElemExprVec(alloc: &Alloc, r: mut BinaryReader, opts: ValidateOptions): WasmError!HeapList[ConstExpr] from alloc {
    cnt_off := r.Offset()
    count := try r.ReadU32()
    if Cast[u64](count) > Cast[u64](r.Remaining()) {
        fail WasmDecodeError(offset: cnt_off, message: "unexpected end")
    }
    var out := HeapList[ConstExpr].New(alloc)
    onerr out.Free(alloc)
    for _ in 0..int(count) {
        var expr := try DecodeConstExpr(alloc, r, opts)
        onerr expr.Free(alloc)
        try out.Push(alloc, expr)
    }
    return out
}

// Verifies the `0x00` elemkind byte required by Element segment flags 1, 2, and 3.
ReadElemKindFuncref(r: mut BinaryReader): WasmDecodeError!void {
    off := r.Offset()
    b := try r.ReadByte()
    if b != 0x00 {
        fail WasmDecodeError(offset: off, message: "malformed elemkind")
    }
}

// Decodes the Element section (id 9, all 8 Core 2.0 encoding flags 0..7).
DecodeElementSection(
    alloc: &Alloc into m,
    r: mut BinaryReader,
    opts: ValidateOptions,
    m: mut WasmModule,
): WasmError!void {
    cnt_off := r.Offset()
    count := try r.ReadU32()
    if count > MaxElements {
        fail WasmDecodeError(offset: cnt_off, message: "too many element segments")
    }
    if Cast[u64](count) > Cast[u64](r.Remaining()) {
        fail WasmDecodeError(offset: cnt_off, message: "unexpected end")
    }
    for _ in 0..int(count) {
        seg_off := r.Offset()
        flags := try r.ReadU32()
        if flags > 7 {
            fail WasmDecodeError(offset: seg_off, message: "malformed element segment flags")
        }
        var mode := ElemModeKind.Active
        var table_idx: u32 = 0
        var has_offset := false
        if flags == 0 || flags == 4 {
            mode = ElemModeKind.Active
            table_idx = 0
            has_offset = true
        } else if flags == 2 || flags == 6 {
            mode = ElemModeKind.Active
            table_idx = try r.ReadU32()
            has_offset = true
        } else if flags == 1 || flags == 5 {
            mode = ElemModeKind.Passive
        } else {
            mode = ElemModeKind.Declarative
        }
        var offset_expr := if has_offset {
            try DecodeConstExpr(alloc, r, opts)
        } else {
            EmptyConstExpr(alloc, seg_off)
        }
        onerr offset_expr.Free(alloc)

        var elem_type := RefType.FuncRef
        if flags == 1 || flags == 2 || flags == 3 {
            try ReadElemKindFuncref(r)
            elem_type = RefType.FuncRef
        } else if flags == 5 || flags == 6 || flags == 7 {
            elem_type = try r.ReadRefType()
        }
        var init_exprs := if flags <= 3 {
            try DecodeElemFuncIdxVec(alloc, r)
        } else {
            try DecodeElemExprVec(alloc, r, opts)
        }
        onerr init_exprs.Free(alloc)
        var es := ElemSegment(
            mode: mode,
            table_idx: table_idx,
            offset_expr: offset_expr,
            elem_type: elem_type,
            init_exprs: init_exprs,
            offset: seg_off,
        )
        onerr es.Free(alloc)
        try m.elements.Push(alloc, es)
    }
}

// Decodes the Code section (id 10), storing locals and raw instruction slices per function.
DecodeCodeSection(
    alloc: &Alloc into m,
    r: mut BinaryReader,
    opts: ValidateOptions,
    m: mut WasmModule,
): WasmError!void {
    cnt_off := r.Offset()
    count := try r.ReadU32()
    if int(count) != m.func_type_indices.Len() {
        fail WasmDecodeError(offset: cnt_off, message: "function and code section have inconsistent lengths")
    }
    for _ in 0..int(count) {
        body_size := try r.ReadU32()
        var br := try r.SubReader(body_size)
        loc_cnt_off := br.Offset()
        loc_decl_count := try br.ReadU32()
        if Cast[u64](loc_decl_count) > Cast[u64](br.Remaining()) {
            fail WasmDecodeError(offset: loc_cnt_off, message: "unexpected end")
        }
        var locals := HeapList[LocalDecl].New(alloc)
        onerr locals.Free(alloc)
        var total_locals: u32 = 0
        for _ in 0..int(loc_decl_count) {
            run_off := br.Offset()
            n := try br.ReadU32()
            vt := try br.ReadValType(opts.simd128)
            sum64 := Cast[u64](total_locals) + Cast[u64](n)
            if sum64 > Cast[u64](MaxLocals) {
                fail WasmDecodeError(offset: run_off, message: "too many locals")
            }
            total_locals = Trunc[u32](sum64)
            try locals.Push(alloc, LocalDecl(count: n, val_type: vt))
        }
        body_offset := br.Offset()
        code_rem := br.Remaining()
        code_slice := try br.ReadBytes(Trunc[u32](code_rem))
        var code := try CopyHeapBytes(alloc, code_slice)
        onerr code.Free(alloc)
        var fb := FuncBody(
            locals: locals,
            total_locals: total_locals,
            code: code,
            body_offset: body_offset,
        )
        onerr fb.Free(alloc)
        try m.codes.Push(alloc, fb)
    }
}

// Decodes the Data section (id 11, flags 0..2).
DecodeDataSection(
    alloc: &Alloc into m,
    r: mut BinaryReader,
    opts: ValidateOptions,
    m: mut WasmModule,
): WasmError!void {
    cnt_off := r.Offset()
    count := try r.ReadU32()
    if count > MaxDataSegments {
        fail WasmDecodeError(offset: cnt_off, message: "too many data segments")
    }
    if dc := m.data_count {
        if dc != count {
            fail WasmDecodeError(offset: cnt_off, message: "data count and data section have inconsistent lengths")
        }
    }
    if Cast[u64](count) > Cast[u64](r.Remaining()) {
        fail WasmDecodeError(offset: cnt_off, message: "unexpected end")
    }
    for _ in 0..int(count) {
        seg_off := r.Offset()
        flags := try r.ReadU32()
        if flags > 2 {
            fail WasmDecodeError(offset: seg_off, message: "malformed data segment flags")
        }
        var mode := DataModeKind.Active
        var mem_idx: u32 = 0
        var has_offset := false
        if flags == 0 {
            mode = DataModeKind.Active
            mem_idx = 0
            has_offset = true
        } else if flags == 1 {
            mode = DataModeKind.Passive
        } else {
            mode = DataModeKind.Active
            mem_idx = try r.ReadU32()
            has_offset = true
        }
        var offset_expr := if has_offset {
            try DecodeConstExpr(alloc, r, opts)
        } else {
            EmptyConstExpr(alloc, seg_off)
        }
        onerr offset_expr.Free(alloc)

        data_len := try r.ReadU32()
        data_slice := try r.ReadBytes(data_len)
        var data := try CopyHeapBytes(alloc, data_slice)
        onerr data.Free(alloc)
        var ds := DataSegment(
            mode: mode,
            mem_idx: mem_idx,
            offset_expr: offset_expr,
            data: data,
            offset: seg_off,
        )
        onerr ds.Free(alloc)
        try m.data_segments.Push(alloc, ds)
    }
}

// Decodes a complete Wasm binary into an owned `WasmModule` using `opts`.
DecodeModuleImpl(alloc: &Alloc, bytes: []u8, opts: ValidateOptions): WasmError!WasmModule from alloc {
    if bytes.Len() > MaxModuleBytes {
        fail WasmDecodeError(offset: 0, message: "module too large")
    }
    var r := BinaryReader.New(bytes, 0)
    // Verify 8-byte header: magic `\0asm` + version `1`.
    if bytes.Len() < 4 {
        fail WasmDecodeError(offset: 0, message: "unexpected end: missing magic header")
    }
    magic := try r.ReadBytes(4)
    if magic[0] != WasmMagic[0] || magic[1] != WasmMagic[1] || magic[2] != WasmMagic[2] || magic[3] != WasmMagic[3] {
        fail WasmDecodeError(offset: 0, message: "magic header not detected")
    }
    if r.Remaining() < 4 {
        fail WasmDecodeError(offset: 4, message: "unexpected end: missing binary version")
    }
    ver := try r.ReadBytes(4)
    if ver[0] != WasmVersion1[0] || ver[1] != WasmVersion1[1] || ver[2] != WasmVersion1[2] || ver[3] != WasmVersion1[3] {
        fail WasmDecodeError(offset: 4, message: "unknown binary version")
    }

    var m := WasmModule.New(alloc)
    onerr m.Free(alloc)

    var last_rank := 0
    for !r.IsEof() {
        sec_off := r.Offset()
        sec_id := try r.ReadByte()
        sec_size := try r.ReadU32()
        var sr := try r.SubReader(sec_size)

        if sec_id == SecCustom {
            try DecodeCustomSection(alloc, mut sr, sec_off, mut m)
            continue
        }
        rank := SectionOrderRank(sec_id) else {
            fail WasmDecodeError(offset: sec_off, message: "malformed section id")
        }
        if rank <= last_rank {
            fail WasmDecodeError(offset: sec_off, message: "unexpected content after last section")
        }
        last_rank = rank

        if sec_id == SecType {
            try DecodeTypeSection(alloc, mut sr, opts, mut m)
        } else if sec_id == SecImport {
            try DecodeImportSection(alloc, mut sr, opts, mut m)
        } else if sec_id == SecFunction {
            try DecodeFunctionSection(alloc, mut sr, mut m)
        } else if sec_id == SecTable {
            try DecodeTableSection(alloc, mut sr, mut m)
        } else if sec_id == SecMemory {
            try DecodeMemorySection(alloc, mut sr, mut m)
        } else if sec_id == SecGlobal {
            try DecodeGlobalSection(alloc, mut sr, opts, mut m)
        } else if sec_id == SecExport {
            try DecodeExportSection(alloc, mut sr, mut m)
        } else if sec_id == SecStart {
            start_idx := try sr.ReadU32()
            m.start_func = some(start_idx)
        } else if sec_id == SecElement {
            try DecodeElementSection(alloc, mut sr, opts, mut m)
        } else if sec_id == SecDataCount {
            dc_off := sr.Offset()
            dc := try sr.ReadU32()
            if dc > MaxDataSegments {
                fail WasmDecodeError(offset: dc_off, message: "too many data segments")
            }
            m.data_count = some(dc)
        } else if sec_id == SecCode {
            try DecodeCodeSection(alloc, mut sr, opts, mut m)
        } else if sec_id == SecData {
            try DecodeDataSection(alloc, mut sr, opts, mut m)
        }
        if !sr.IsEof() {
            fail WasmDecodeError(offset: sr.Offset(), message: "section size mismatch")
        }
    }

    if m.func_type_indices.Len() != m.codes.Len() {
        fail WasmDecodeError(offset: r.Offset(), message: "function and code section have inconsistent lengths")
    }
    if dc := m.data_count {
        if int(dc) != m.data_segments.Len() {
            fail WasmDecodeError(offset: r.Offset(), message: "data count and data section have inconsistent lengths")
        }
    }
    return m
}
