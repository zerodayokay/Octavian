// Why: Glint's bytecode driver and generated emitters need a uniform operand descriptor, an out-of-line slow-path queue, and a fallback call to the generic-op dispatch shim.
// What: `OperandsMax`, `Operands`, `Operands.New`, `Deferred`, `Glint.Defer`, `Glint.EmitDeferred`, and `Glint.CallGeneric`.
// How: Decodes bytecode operands into `Operands`, queues slow paths via `Glint.Defer` so fast paths fall through inline, and emits all queued slow paths out of line via `Glint.EmitDeferred` before `Tail`.

import layout
import masm_x64

/// The most operands a Lumen instruction has (Spectrum's operand rows, `oct_front.spectrum.ops`).
export const OperandsMax: int = 5

/// One bytecode's operands as the driver decoded them, indexed by the operand's position in its Spectrum row.
/// A `Reg` operand's `cell` is its Lumen cell's displacement from rbx (`this` at `LumenThis`, register j at
/// `LumenArgs + 8 j`); a `RegRun`'s `cell` is its first register's and its `imm` the count; an `Imm`'s `imm` is its
/// value (a script constant: emit it only through `ScriptImm`); a `Const`, `Slot`, `Intrinsic`, `Capture` or `Index`
/// operand's `imm` is its index; a `Jump`'s `target` is the label bound at its target's bytecode.
export struct Operands {
    /// The instruction's bytecode offset: its pc-table key and the generic shim's argument.
    export pc: u32
    /// Verified function owning this site. Zero for a standalone emitter.
    export fn_index: u32
    /// Number of lexical captures, excluding any class element plan.
    export capture_count: int
    /// True only on a route that saves all nonvolatile vector registers.
    export full_entry: bool
    /// The key is the canonical length atom.
    export string_length: bool
    /// Try an IC read on the primitive string prototype.
    export string_method: bool
    /// Candidate builtin for a call, always guarded against the callee.
    export char_code_at: u32
    /// Verified own-key builtin sampled at this exact call signature.
    export has_own: u32
    /// The instruction's IC site index (its `Slot` operand's site in the code record's IC table), or none.
    export ic_site: ?u32
    /// Where a sentinel answer of this instruction jumps: the handler covering its offset, or the frame's sentinel
    /// exit (filled from the exception table).
    export sentinel: Label
    /// Per operand: the Lumen cell displacement of a `Reg` or the first of a `RegRun`.
    export cell: [5]i32
    /// Per operand: the immediate, count or index.
    export imm: [5]i64
    /// Per operand: the target label of a `Jump`.
    export target: [5]Label
}

/// The operands of the instruction at bytecode offset pc, its sentinel answers to `sentinel`, every slot zero (the
/// driver fills the operands its row names). O(1).
export Operands.New(pc: u32, sentinel: Label): Operands {
    unset := masm_x64.Label(id: 0)
    return Operands(pc: pc, fn_index: 0, capture_count: 0, full_entry: false, string_length: false, string_method: false, char_code_at: 0, has_own: 0, ic_site: none, sentinel: sentinel, cell: [0; 5], imm: [0; 5], target: [unset; 5])
}

/// A deferred slow path (`Glint.Defer`): the fast path jumps to `entry` on a miss and binds `resume` where it
/// rejoins; the slow path, placed by `Glint.EmitDeferred`, calls the generic shim and jumps to `resume`.
export struct Deferred {
    /// The slow path's start: the target of the fast path's guards.
    export entry: Label
    /// Where the slow path rejoins: the emitter binds it after its fast path (`Glint.Bind`).
    export resume: Label
}

// The kinds of a queued slow path.
enum CallSlowKind: u8 {
    // The generic-op call of `Glint.Defer`.
    Generic
    // The frame-push slow path of `Glint.CallJs`.
    FramePush
}

// A queued slow path: its labels, the sentinel target, the static depth at its site, and a generic one's op and pc.
struct CallSlow {
    kind: CallSlowKind
    entry: Label
    resume: Label
    sentinel: Label
    depth: int
    op: u16
    pc: u32
}

// Glint.Queue appends s to the slow-path queue; out of memory is the emitter's fault (`OutOfMemory`).
Glint.Queue(mut self, s: CallSlow) {
    self.slow.Push(s) else {
        self.Refuse(Fault.OutOfMemory)
    }
}

/// Defers the generic path of operation `op` (a `oct_front.spectrum.ops.Op` tag) at the instruction ops names: a
/// call of the generic-op shim, its sentinel test to `ops.sentinel`, and the jump back to `resume`, all placed out of
/// line by `EmitDeferred`. The fast path's static depth is the slow path's. Amortized O(1).
export Glint.Defer(mut self, op: u16, ops: &Operands): Deferred {
    d := Deferred(entry: self.NewLabel(), resume: self.NewLabel())
    self.Queue(CallSlow(kind: CallSlowKind.Generic, entry: d.entry, resume: d.resume, sentinel: ops.sentinel, depth: self.frame.sp_off, op: op, pc: ops.pc))
    return d
}

/// Emits every queued slow path in order, out of line after the body, and empties the queue: the driver calls it
/// after the last bytecode and before `Tail`. O(queued paths).
export Glint.EmitDeferred(mut self) {
    for i in 0..self.slow.Len() {
        s := self.slow.Items()[i]
        if s.kind == CallSlowKind.FramePush {
            self.frame.EmitJsPushSlow(mut self.code, &JsPushSlow(entry: s.entry, retry: s.resume, sentinel: s.sentinel, depth: s.depth))
        } else {
            self.Bind(s.entry)
            _ = self.CallGenericAt(s.depth, s.op, s.pc, s.sentinel)
            self.Jmp(s.resume)
        }
    }
    self.slow.Clear()
}

/// Calls the generic-op dispatch shim for operation `op` at the instruction ops names (`ShimId.GenericOp`):
/// argument 1 the op id, argument 2 the bytecode offset; the shim reads
/// the operands from the bytecode and the Lumen frame and writes its result to its cell, answering a sentinel, which
/// jumps to `ops.sentinel`, or an op-specific word in rax (a branch's condition). The caller has written every live
/// value back to its cell. Returns the return address's label. O(1).
export Glint.CallGeneric(mut self, op: u16, ops: &Operands): Label {
    return self.CallGenericAt(self.frame.sp_off, op, ops.pc, ops.sentinel)
}

// Glint.CallGenericAt is the generic call at static depth `depth`.
Glint.CallGenericAt(mut self, depth: int, op: u16, pc: u32, sentinel: Label): Label {
    if !self.frame.CallBodyReady(depth) {
        self.Refuse(Fault.BadForm)
        return self.NewLabel()
    }
    a1 := self.ShimArg(1) else {
        return self.NewLabel()
    }
    a2 := self.ShimArg(2) else {
        return self.NewLabel()
    }
    self.code.enc.MovRI(Width.W32, a1, i32(op))
    self.code.enc.MovRI(Width.W32, a2, Trunc[i32](pc))
    id := ShimId.GenericOp
    return CallShimSeq(mut self.code, self.frame.abi, depth, id, id.Effects(), some(Trunc[i32](layout.GlintLumenOffset)), some(sentinel))
}
