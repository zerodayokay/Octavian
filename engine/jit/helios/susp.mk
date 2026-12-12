// Why: Helios compiles generators by lowering suspension points into generator-object saves and continuation blocks while splitting resumption into a dedicated entry.
// What: SuspStateOff, SuspIndexOff, SuspCountOff, SuspWordsOff, SuspStateSuspended, SuspLowering, SuspRow, and SuspLive.
// How: Wraps an inner BuildLowering to intercept Yield, Await, GenStart, and GenResumeMode: Yield stores live registers and header words into the generator object and returns, continuing bytecode lowering in the dead/resume-arm cursor.

import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.stack
import oct_heap.word

/// The generator object's state field, as an int32 value word (provisional offset).
export const SuspStateOff: u64 = 8
/// The resume index field.
export const SuspIndexOff: u64 = 16
/// The saved count n.
export const SuspCountOff: u64 = 32
/// The first of the n saved value words.
export const SuspWordsOff: u64 = 40
/// The state "suspended at a yield or an await" (in generator state order: suspended-start, suspended-yield, executing,
/// completed).
export const SuspStateSuspended: i32 = 1

// No resume arms: the body's build.
const OsrSuspNoArms: []helios_ir.BlockId = []

/// The suspension lowering: `Yield`, `Await`, `GenStart` and `GenResumeMode` are lowered here, every other
/// bytecode by `inner`. In a resume entry's build (`SuspResumeBuild`) a suspension continues in its point's arm.
export view struct SuspLowering[L: BuildLowering] {
    inner: L
    gen_reg: u32
    // The resume entry's arms, one per suspend point in table order, or none for the body.
    arms: []helios_ir.BlockId
    mode_block: helios_ir.BlockId
    mode_pc: u32
}

/// The lowering of a generator's body (its default entry's build): `inner` for every other bytecode, the generator
/// object in register `gen_reg`.
export SuspLowering[L].Body(inner: L, gen_reg: u32): SuspLowering[L] from inner {
    return SuspLowering[L](inner: inner, gen_reg: gen_reg, arms: OsrSuspNoArms, mode_block: helios_ir.NoBlock, mode_pc: 0)
}

impl[L: BuildLowering] BuildLowering for SuspLowering[L] {
    Lower[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
        match ins.op {
            ops.Op.Yield {
                point := try OsrSuspPoint(b.Record(), ins, self.gen_reg)
                try OsrSuspend(b, g, ins, &point.row, self.gen_reg)
                try self.Continue(b, g, ins, &point)
            }
            ops.Op.YieldResult {
                // The OSR suspension ABI wraps the yielded value. Keep
                // identity and deferred accessors intact in the VM.
                fail helios_ir.UnsupportedError()
            }
            ops.Op.Await {
                // OCT: Unsupported. Returning `s` as a `Yield` does would hand an ordinary JS caller
                // the awaited value where async functions must return their promise.
                fail helios_ir.UnsupportedError()
            }
            ops.Op.GenStart {
                if OsrSuspStartsSuspended(b.Record().kind) {
                    // Resumption sends the start suspension to Ray. A resume graph may skip GenStart only in the dead
                    // prefix, not in a loop that can revisit it after resumption.
                    if self.arms.Len() == 0 || b.Pc() != 0 || b.Cfg().IsHeader(b.Cfg().BlockOf(0)) {
                        fail helios_ir.UnsupportedError()
                    }
                    return helios_ir.NoNode
                }
                return try self.inner.Lower(b, g, cells, ins)
            }
            ops.Op.GenResumeMode {
                if b.Block() != self.mode_block || b.Pc() != self.mode_pc {
                    fail helios_ir.UnsupportedError()
                }
                self.mode_block = helios_ir.NoBlock
            }
            _ {
                // A reserved generator register must still name the same value at every staged save.
                defs := try BldUseDef(ins, b.RegCount())
                for k in 0..defs.wn {
                    if defs.wlo[k] <= self.gen_reg && self.gen_reg < defs.whi[k] {
                        fail helios_ir.UnsupportedError()
                    }
                }
                return try self.inner.Lower(b, g, cells, ins)
            }
        }
        return helios_ir.NoNode
    }
}

// True for a function kind whose `GenStart` suspends at the start: a generator or an async generator.
OsrSuspStartsSuspended(kind: lumen.FunctionKind): bool {
    return kind == lumen.FunctionKind.Generator || kind == lumen.FunctionKind.AsyncGenerator
}

/// Suspend point `i`'s row of `rec`'s suspend table, failing on an index past it.
export SuspRow(rec: &lumen.CodeRecord, i: i64): layout.CompileError!lumen.SuspendEntry {
    if i < 0 || i >= i64(rec.suspends.Len()) {
        fail layout.CompileError.Internal()
    }
    return rec.suspends.Items()[int(i)]
}

/// True when register `r` (the unified numbering) is in `row`'s live bitmap, whose bit j is local register j,
/// register 1 + A + j.
export SuspLive(rec: &lumen.CodeRecord, row: &lumen.SuspendEntry, r: int): bool {
    j := r - 1 - int(rec.param_count)
    if j < 0 || j >= int(row.live_bitmap_bits) {
        return false
    }
    at := int(row.live_bitmap_off) + (j >> 3)
    if at >= rec.suspend_bitmaps.Len() {
        return false
    }
    return (rec.suspend_bitmaps.Items()[at] >> Trunc[u8](j & 7)) & 1 != 0
}

// True when the suspension at `row` saves register `r`: `this` and the declared arguments always, a local
// when its bit is set.
OsrSuspSaved(rec: &lumen.CodeRecord, row: &lumen.SuspendEntry, r: int): bool {
    return r >= 0 && (r <= int(rec.param_count) || SuspLive(rec, row, r))
}

struct OsrPoint {
    row: lumen.SuspendEntry
    mode: int
    value: int
}

// LV11's table row can be used for a Keep exit even when its Yield never ran. Check it before wiring either path.
OsrSuspPoint(rec: &lumen.CodeRecord, y: &lumen.DecodedInstr, gen_reg: u32): layout.CompileError!OsrPoint {
    row := try SuspRow(rec, y.operands[2].val)
    if row.suspend_pc != y.pc || u64(row.resume_pc) != u64(y.pc) + u64(y.len) ||
        row.live_bitmap_bits != rec.reg_count ||
        int(row.live_bitmap_off) + (int(row.live_bitmap_bits) + 7) / 8 > rec.suspend_bitmaps.Len() {
        fail layout.CompileError.Internal()
    }
    m := lumen.DecodeInstruction(rec.code.Items(), row.resume_pc) else { fail layout.CompileError.Internal() }
    if m.op != ops.Op.GenResumeMode {
        fail layout.CompileError.Internal()
    }
    regs := 1 + int(rec.param_count) + int(rec.reg_count)
    d := y.operands[0].val
    mode := m.operands[0].val
    value := m.operands[1].val
    if d < 0 || d >= i64(regs) || mode < 0 || mode >= i64(regs) || value < 0 || value >= i64(regs) {
        fail layout.CompileError.Internal()
    }
    if int(gen_reg) >= regs || !OsrSuspSaved(rec, &row, int(gen_reg)) ||
        i64(gen_reg) == d || i64(gen_reg) == mode || i64(gen_reg) == value {
        fail helios_ir.UnsupportedError()
    }
    return OsrPoint(row: row, mode: int(mode), value: int(value))
}

// Stores `v` to generator object `obj`'s field at byte offset `off`, at the end of block `b`, with the write barrier
// (CT6) when `v` may be a reference.
OsrSuspStore(g: mut helios_ir.Graph, b: helios_ir.BlockId, obj: helios_ir.NodeId, off: u64, v: helios_ir.NodeId, barrier: bool): layout.CompileError!void {
    st := try g.AddImm(b, helios_ir.Op.StoreField, helios_ir.Rep.None, off, &[obj, v])
    if barrier {
        try g.SetFlags(st, helios_ir.StoreBarrier)
    }
    try g.SetLocs(st, helios_ir.LocSet.Unknown())
}

// A value word constant at the end of block `b`.
OsrSuspConst(g: mut helios_ir.Graph, b: helios_ir.BlockId, w: u64): layout.CompileError!helios_ir.NodeId {
    return try g.AddImm(b, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, w, helios_ir.NoInputs)
}

// Lowers suspension `ins` (`Yield d, s, i`): the saved cells into the generator object in frame order, then the
// state, index and count, then the return of `s`, which ends the current block.
OsrSuspend(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, row: &lumen.SuspendEntry, gen_reg: u32): layout.CompileError!void {
    // The values at the suspension are the eager frame state's (every register is live at a suspension).
    fs := try b.EagerState(g)
    rec := b.Record()
    blk := b.Block()
    obj := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[try b.Reg(int(gen_reg))])
    var k: u64 = 0
    hdr: [3]int = [helios_ir.FsCallee, helios_ir.FsNewTarget, helios_ir.FsThis]
    for slot in hdr {
        try OsrSuspStore(g, blk, obj, SuspWordsOff + 8 * k, try OsrSuspValue(g, blk, fs, slot), true)
        k += 1
    }
    for r in 1..b.RegCount() {
        if OsrSuspSaved(rec, row, r) {
            try OsrSuspStore(g, blk, obj, SuspWordsOff + 8 * k, try OsrSuspValue(g, blk, fs, BuildFsSlot(r)), true)
            k += 1
        }
    }
    // The state, index and count are int32 words, never references: no barrier.
    try OsrSuspStore(g, blk, obj, SuspStateOff, try OsrSuspConst(g, blk, word.BoxInt32(SuspStateSuspended)), false)
    try OsrSuspStore(g, blk, obj, SuspIndexOff, try OsrSuspConst(g, blk, word.BoxInt32(Trunc[i32](ins.operands[2].val))), false)
    try OsrSuspStore(g, blk, obj, SuspCountOff, try OsrSuspConst(g, blk, word.BoxInt32(Trunc[i32](k))), false)
    _ = try g.SetReturn(blk, try b.Reg(int(ins.operands[1].val)))
}

// Frame-state value `slot` of `fs`, or `undefined` (a constant in block `b`) for a register with none.
OsrSuspValue(g: mut helios_ir.Graph, b: helios_ir.BlockId, fs: helios_ir.FrameStateId, slot: int): layout.CompileError!helios_ir.NodeId {
    v := g.FrameStateValue(fs, slot)
    if v != helios_ir.NoNode {
        return v
    }
    return try OsrSuspConst(g, b, word.Undefined)
}

// Where the build goes on after suspension `ins` at point `row`: in the body, a block no edge reaches (`d` some
// value); in a resume entry's build, the point's arm, whose loads of the point's saved cells, in cell order, are the
// cursor (entry recipe in reverse), plus the sent/mode cells, with `undefined` for an
// unsaved register. Read each frame cell once. O(registers), in the suspension's own unit.
SuspLowering[L].Continue(mut self, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, point: &OsrPoint): layout.CompileError!void {
    d := int(ins.operands[0].val)
    self.mode_pc = point.row.resume_pc
    if self.arms.Len() == 0 {
        cont := try g.AddBlock()
        b.SetBlock(cont)
        self.mode_block = cont
        return
    }
    i := int(ins.operands[2].val)
    if i >= self.arms.Len() {
        fail layout.CompileError.Internal()
    }
    cont := self.arms[i]
    b.SetBlock(cont)
    self.mode_block = cont
    var undef := helios_ir.NoNode
    for r in 0..b.RegCount() {
        var v := helios_ir.NoNode
        if r == d || r == point.mode || r == point.value || OsrSuspSaved(b.Record(), &point.row, r) {
            v = try OsrLoad(g, cont, stack.CellThis + Trunc[u64](r))
        } else {
            if undef == helios_ir.NoNode {
                undef = try OsrSuspConst(g, cont, word.Undefined)
            }
            v = undef
        }
        try b.InitReg(r, v)
    }
}
