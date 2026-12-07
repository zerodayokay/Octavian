// The 12-jit.md 3.12 harness over the vector, VEX and bit-count forms (L4-19), on M01's machinery (tests_disasm.mk):
// every form at every length it has, over every register in each of its register fields (all 16 x 16 pairs; for
// three-register forms every (a, b) pair with a rotating destination, and every triple for one operation of each
// prefix shape) and the sample memory operands, encoded into one `v3` encoder, disassembled by llvm-objdump and
// compared line by line with the intended instruction (tests_vec_text.mk).

const Lens: [2]VecLen = [VecLen.L128, VecLen.L256]
const Dwords: [2]Width = [Width.W32, Width.W64]
const VecImms: [6]u8 = [0, 1, 0x1B, 0x7F, 0x80, 0xFF]
const VecCounts: [7]u8 = [0, 1, 5, 8, 15, 63, 255]

// The operations swept over every register triple: a commutative one, a non-commutative one, a 0F 38 one, a scalar
// one and a shift by a vector count.
const FullTriples: [5]VecOp = [VecOp.Addpd, VecOp.Psubd, VecOp.Pminsd, VecOp.Subsd, VecOp.Pslld]

// LenOk is true when an operation with info has a VEX form of length l.
LenOk(info: &OpInfo, l: VecLen): bool {
    return l == VecLen.L128 || !info.Has(FScalar)
}

// Harness.MemAt is the k-th memory operand of a memory sweep: one operand for k < 16, then every sample.
MemAt(ms: []Mem, k: int): Mem {
    return if k < 16 { ms[k * 7 % ms.Len()] } else { ms[k - 16] }
}

// Harness.SseOp emits one legacy VecOp form, register or memory, with its text.
Harness.SseOp(mut self, op: VecOp, d: Xmm, s: Xmm, m: ?Mem): OutOfMemory!void {
    info := op.Info()
    try self.Mark()
    try self.want.Mn(VecOpNames[Cast[int](u8(op))])
    try self.want.X(VecLen.L128, d)
    if mm := m {
        self.code.enc.SseRM(op, d, mm)
        try self.want.VMem(VecOpPtr(&info, VecLen.L128), &mm)
    } else {
        self.code.enc.SseRR(op, d, s)
        try self.want.X(VecLen.L128, s)
    }
    try self.want.End()
}

// Harness.VexOp emits one VEX VecOp form `vop d, a, b` (or `vop d, a, [m]`), with its text: a shift's count always
// an XMM operand, and the sources swapped where the operation commutes (the test's own Commutes) in map 0F and
// ShortSwap holds, which is where the encoder must swap them for the two-byte prefix (Enc.VexRRR).
Harness.VexOp(mut self, op: VecOp, l: VecLen, d: Xmm, a: Xmm, b: Xmm, m: ?Mem): OutOfMemory!void {
    info := op.Info()
    try self.Mark()
    try self.want.VMn(true, VecOpNames[Cast[int](u8(op))])
    try self.want.X(l, d)
    if mm := m {
        self.code.enc.VexRRM(op, l, d, a, mm)
        try self.want.X(l, a)
        try self.want.VMem(VecOpPtr(&info, l), &mm)
    } else {
        self.code.enc.VexRRR(op, l, d, a, b)
        swap := Commutes(op) && info.code.map == Map0F && ShortSwap(a, b)
        try self.SwapMark(swap)
        try self.want.X(l, if swap { b } else { a })
        try self.want.X(if info.Has(FCount) { VecLen.L128 } else { l }, if swap { a } else { b })
    }
    try self.want.End()
}

// Harness.SwapMark records the open line in `swaps` when its sources are written swapped.
Harness.SwapMark(mut self, swap: bool): OutOfMemory!void {
    if swap {
        try self.swaps.Push(self.want.lines)
    }
}

// Harness.VecOps sweeps every VecOp: the legacy forms over every register pair and memory operand, the VEX forms at
// each length over every (a, b) pair and memory operand, and every triple for FullTriples.
Harness.VecOps(mut self, ms: []Mem): OutOfMemory!void {
    for t in 0..VecOpCount {
        op := VecOpAt(t)
        info := op.Info()
        for i in 0..256 {
            try self.SseOp(op, XAt(i / 16), XAt(i), none)
        }
        for k in 0..16 + ms.Len() {
            try self.SseOp(op, XAt(k), XAt(0), some(MemAt(ms, k)))
        }
        for l in Lens {
            if !LenOk(&info, l) {
                continue
            }
            for i in 0..256 {
                try self.VexOp(op, l, XAt(i * 7 + 3), XAt(i / 16), XAt(i), none)
            }
            for k in 0..16 + ms.Len() {
                try self.VexOp(op, l, XAt(k), XAt(k * 5 + 1), XAt(0), some(MemAt(ms, k)))
            }
        }
    }
    for op in FullTriples {
        for i in 0..4096 {
            try self.VexOp(op, VecLen.L128, XAt(i / 256), XAt(i / 16), XAt(i), none)
        }
    }
}

// Harness.UnOne emits one VecUn form, legacy (`vex` false, length L128) or VEX, register or memory, with its text.
Harness.UnOne(mut self, vex: bool, op: VecUn, l: VecLen, d: Xmm, s: Xmm, m: ?Mem): OutOfMemory!void {
    lens := VecUnLens(op, l)
    try self.Mark()
    try self.want.VMn(vex, VecUnNames[Cast[int](u8(op))])
    try self.want.X(lens.d, d)
    if mm := m {
        if vex {
            self.code.enc.VexUnRM(op, l, d, mm)
        } else {
            self.code.enc.SseUnRM(op, d, mm)
        }
        try self.want.VMem(VecUnPtr(op, l), &mm)
    } else {
        if vex {
            self.code.enc.VexUnRR(op, l, d, s)
        } else {
            self.code.enc.SseUnRR(op, d, s)
        }
        try self.want.X(lens.s, s)
    }
    try self.want.End()
}

// Harness.VecUns sweeps every VecUn, legacy and VEX at each length it has, over every register pair and memory operand.
Harness.VecUns(mut self, ms: []Mem): OutOfMemory!void {
    for t in 0..VecUnCount {
        op := VecUnAt(t)
        for form in 0..3 {
            vex := form > 0
            l := if form == 2 { VecLen.L256 } else { VecLen.L128 }
            shape := op.Info().shape
            if l == VecLen.L256 && (shape == ShapeScalar64 || shape == ShapeScalar32) {
                continue
            }
            for i in 0..256 {
                try self.UnOne(vex, op, l, XAt(i / 16), XAt(i), none)
            }
            for k in 0..16 + ms.Len() {
                try self.UnOne(vex, op, l, XAt(k), XAt(0), some(MemAt(ms, k)))
            }
        }
    }
}

// Harness.MoveOne emits one move: a load (`load`), a store, or a register copy when m is none.
Harness.MoveOne(mut self, vex: bool, op: VecMove, l: VecLen, x: Xmm, y: Xmm, m: ?Mem, load: bool): OutOfMemory!void {
    try self.Mark()
    try self.want.VMn(vex, VecMoveNames[Cast[int](u8(op))])
    if mm := m {
        if load {
            if vex {
                self.code.enc.VexLoad(op, l, x, mm)
            } else {
                self.code.enc.SseLoad(op, x, mm)
            }
            try self.want.X(l, x)
            try self.want.VMem(MovePtr(op, l), &mm)
        } else {
            if vex {
                self.code.enc.VexStore(op, l, mm, x)
            } else {
                self.code.enc.SseStore(op, mm, x)
            }
            try self.want.VMem(MovePtr(op, l), &mm)
            try self.want.X(l, x)
        }
    } else {
        if vex {
            self.code.enc.VexMov(op, l, x, y)
        } else {
            self.code.enc.SseMov(op, x, y)
        }
        try self.want.X(l, x)
        try self.want.X(l, y)
    }
    try self.want.End()
}

// Harness.Moves sweeps every move: register copies of the whole-vector moves over every pair, loads and stores over
// every memory operand, legacy and VEX at each length.
Harness.Moves(mut self, ms: []Mem): OutOfMemory!void {
    for t in 0..VecMoveCount {
        op := VecMoveAt(t)
        for form in 0..3 {
            vex := form > 0
            l := if form == 2 { VecLen.L256 } else { VecLen.L128 }
            if l == VecLen.L256 && op.Scalar() {
                continue
            }
            if !op.Scalar() {
                for i in 0..256 {
                    try self.MoveOne(vex, op, l, XAt(i / 16), XAt(i), none, false)
                }
            }
            for k in 0..16 + ms.Len() {
                try self.MoveOne(vex, op, l, XAt(k), XAt(0), some(MemAt(ms, k)), true)
                try self.MoveOne(vex, op, l, XAt(k), XAt(0), some(MemAt(ms, k)), false)
            }
        }
    }
}

// Harness.Imm8 appends a vector immediate (unsigned).
Harness.Imm8(mut self, v: u8): OutOfMemory!void {
    try self.want.Imm(i64(v))
}

// Harness.Shuffles sweeps the shuffles over every register pair (rotating immediates), every memory operand and every
// sample immediate, and the immediate shifts over every register pair and count, legacy and VEX.
Harness.Shuffles(mut self, ms: []Mem): OutOfMemory!void {
    for t in 0..3 {
        op := Cast[VecShuf](Trunc[u8](t))
        for form in 0..3 {
            vex := form > 0
            l := if form == 2 { VecLen.L256 } else { VecLen.L128 }
            for i in 0..256 + ms.Len() {
                imm := VecImms[i % VecImms.Len()]
                d := XAt(i / 16)
                try self.Mark()
                try self.want.VMn(vex, VecShufNames[t])
                try self.want.X(l, d)
                if i < 256 {
                    if vex {
                        self.code.enc.VexShufRR(op, l, d, XAt(i), imm)
                    } else {
                        self.code.enc.SseShufRR(op, d, XAt(i), imm)
                    }
                    try self.want.X(l, XAt(i))
                } else {
                    m := ms[i - 256]
                    if vex {
                        self.code.enc.VexShufRM(op, l, d, m, imm)
                    } else {
                        self.code.enc.SseShufRM(op, d, m, imm)
                    }
                    try self.want.VMem(VecPtr(l), &m)
                }
                try self.Imm8(imm)
                try self.want.End()
            }
        }
    }
    try self.ShiftImms()
}

// Harness.ShiftImms sweeps the immediate shifts: legacy over every register and count, VEX over every pair.
Harness.ShiftImms(mut self): OutOfMemory!void {
    for t in 0..VecShiftCount {
        op := Cast[VecShiftImm](Trunc[u8](t))
        for i in 0..16 * VecCounts.Len() {
            c := VecCounts[i / 16]
            try self.Mark()
            self.code.enc.SseShiftI(op, XAt(i), c)
            try self.want.Mn(VecShiftNames[t])
            try self.want.X(VecLen.L128, XAt(i))
            try self.Imm8(c)
            try self.want.End()
        }
        for l in Lens {
            for i in 0..256 {
                c := VecCounts[i % VecCounts.Len()]
                try self.Mark()
                self.code.enc.VexShiftI(op, l, XAt(i / 16), XAt(i), c)
                try self.want.VMn(true, VecShiftNames[t])
                try self.want.X(l, XAt(i / 16))
                try self.want.X(l, XAt(i))
                try self.Imm8(c)
                try self.want.End()
            }
        }
    }
}

// Harness.CmpMn starts a compare's line: `[v]cmp<pred><suffix>`.
Harness.CmpMn(mut self, vex: bool, op: VecCmp, pred: CmpPred): OutOfMemory!void {
    try self.want.Str(if vex { "vcmp" } else { "cmp" })
    try self.want.Str(CmpPredNames[Cast[int](u8(pred))])
    try self.want.Mn(VecCmpSuffixes[Cast[int](u8(op))])
}

// Harness.Compares sweeps the compares with every predicate over every register pair and every memory operand.
Harness.Compares(mut self, ms: []Mem): OutOfMemory!void {
    for t in 0..VecCmpCount {
        op := Cast[VecCmp](Trunc[u8](t))
        info := op.Info()
        for i in 0..256 + ms.Len() {
            // The predicate's stride is coprime to the registers', so every predicate meets every register pair kind.
            pred := Cast[CmpPred](Trunc[u8]((i / 16 + i) % 8))
            d := XAt(i / 16)
            scalar_ptr := if info.code.pp == PpF3 { DwordPtr } else { QwordPtr }
            ptr := if info.Has(FScalar) { scalar_ptr } else { XmmwordPtr }
            try self.Mark()
            try self.CmpMn(false, op, pred)
            try self.want.X(VecLen.L128, d)
            if i < 256 {
                self.code.enc.SseCmpRR(op, pred, d, XAt(i))
                try self.want.X(VecLen.L128, XAt(i))
            } else {
                m := ms[i - 256]
                self.code.enc.SseCmpRM(op, pred, d, m)
                try self.want.VMem(ptr, &m)
            }
            try self.want.End()
            for l in Lens {
                if !LenOk(&info, l) {
                    continue
                }
                a := XAt(i * 3 + 5)
                try self.Mark()
                try self.CmpMn(true, op, pred)
                try self.want.X(l, d)
                if i < 256 {
                    self.code.enc.VexCmpRRR(op, pred, l, d, a, XAt(i))
                    // Packed only: a scalar compare takes its upper lanes from a.
                    swap := Symmetric(pred) && !info.Has(FScalar) && ShortSwap(a, XAt(i))
                    try self.SwapMark(swap)
                    try self.want.X(l, if swap { XAt(i) } else { a })
                    try self.want.X(l, if swap { a } else { XAt(i) })
                } else {
                    try self.want.X(l, a)
                    m := ms[i - 256]
                    self.code.enc.VexCmpRRM(op, pred, l, d, a, m)
                    try self.want.VMem(if info.Has(FScalar) { scalar_ptr } else { VecPtr(l) }, &m)
                }
                try self.want.End()
            }
        }
    }
}
