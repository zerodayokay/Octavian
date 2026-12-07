// RxEmitter: call-free regex code emitter over `masm_x64.Enc` (engine docs section 9, J41; L5-17).
//
// `RxEmitter` keeps `enc` private and intentionally provides NO call methods (`CallR`, `CallM`, `CallL`, `CallStub`,
// `CallShim`, `CallCode`), enforcing J41 by construction. All displacements use named constants (`OffState*`,
// `OffEntry*`, `FrameSlot*`, `NoDisp`, `layout.*`) so `oct_lint`'s `jit-disp` sees zero literal displacements.

import layout
import oct_platform.cpu
import masm_x64

// Fixed register assignments inside compiled regex code:
// - r12: input byte pointer (`b_ptr`)
// - r13: input byte length (`b_len`)
// - r14: `MatchState` pointer (`state_ptr`)
// - r15: remaining step budget (`i64`)
// - rbx: current `Loc` (`(byte << 1) | odd`)
// - rax, rcx, rdx, rsi, rdi, r8..r11: scratch registers (rdi/rsi saved in Win64 prologue)
const RegInput: masm_x64.Gpr = masm_x64.Gpr.R12
const RegLen: masm_x64.Gpr = masm_x64.Gpr.R13
const RegState: masm_x64.Gpr = masm_x64.Gpr.R14
const RegBudget: masm_x64.Gpr = masm_x64.Gpr.R15
const RegLoc: masm_x64.Gpr = masm_x64.Gpr.Rbx

// Callee-saved stack frame slots relative to `rbp` (below the `FrameKindRegex` descriptor at `[rbp - 8]`).
// Both frame sizes satisfy `frame_size % 16 == 8` and `frame_size <= 256` (engine docs section 9).
const FrameSlotRbx: i32 = -16
const FrameSlotR12: i32 = -24
const FrameSlotR13: i32 = -32
const FrameSlotR14: i32 = -40
const FrameSlotR15: i32 = -48
const FrameSlotRdi: i32 = -56
const FrameSlotRsi: i32 = -64

const SysVFrameSize: i32 = 40
const Win64FrameSize: i32 = 56

// Named displacement constants for `jit-disp` compliance.
const NoDisp: i32 = 0
const ByteOffOne: i32 = 1
const ByteOffTwo: i32 = 2
const ByteOffThree: i32 = 3
const ElemOffsetIdx: i32 = 8
const SimdShortVecBytes: i32 = 16

/// Call-free regex emitter over `masm_x64.Enc` with regex-specific SIMD, bitmap, stack, and poll primitives.
export view struct RxEmitter {
    enc: masm_x64.Enc
    features: cpu.FeatureSet
    blinding_key: u64
    blind_seq: u64
}

/// Creates a new `RxEmitter` for CPU feature set `features` using `DefaultBlindingKey`.
export RxEmitter.New(a: &Arena, features: cpu.FeatureSet): RxEmitter {
    return RxEmitter(
        enc: masm_x64.Enc.NewFor(a, features),
        features: features,
        blinding_key: DefaultBlindingKey,
        blind_seq: 0,
    )
}

/// Creates a new `RxEmitter` for `features` and explicit SX15 `blinding_key`.
export RxEmitter.NewWithKey(a: &Arena, features: cpu.FeatureSet, blinding_key: u64): RxEmitter {
    key := if blinding_key != 0 { blinding_key } else { DefaultBlindingKey }
    return RxEmitter(
        enc: masm_x64.Enc.NewFor(a, features),
        features: features,
        blinding_key: key,
        blind_seq: 0,
    )
}

RxEmitter.NextMask64(mut self): u64 {
    self.blind_seq +%= 1
    var z := self.blinding_key +% self.blind_seq *% 0x9E37_79B9_7F4A_7C15
    z = (z ^ (z >> 30)) *% 0xBF58_476D_1CE4_E5B9
    z = (z ^ (z >> 27)) *% 0x94D0_49BB_1331_11EB
    z = z ^ (z >> 31)
    if z == 0 {
        return 0xD6E8_FEB8_6659_FD93
    }
    return z
}

HasWin32Overlap(cand: u64, secret: u64): bool {
    if cand == secret {
        return true
    }
    for si in 0..5 {
        w := Trunc[u32](secret >> Cast[u64](si * 8))
        for ci in 0..5 {
            if Trunc[u32](cand >> Cast[u64](ci * 8)) == w {
                return true
            }
        }
    }
    return false
}

HasByte(word32: u32, b: u8): bool {
    for i in 0..4 {
        if Trunc[u8](word32 >> Cast[u32](i * 8)) == b {
            return true
        }
    }
    return false
}

/// Derives a 32-bit SX15 blinding mask for `val` avoiding clear-byte collisions.
export RxEmitter.Mask32For(mut self, val: u32): u32 {
    for _ in 0..64 {
        k := Trunc[u32](self.NextMask64())
        masked := val ^ k
        if k == 0 || k == val || masked == 0 || masked == val {
            continue
        }
        if val > 127 {
            ki := Trunc[i32](k)
            mi := Trunc[i32](masked)
            if (ki >= -128 && ki <= 127) || (mi >= -128 && mi <= 127) {
                continue
            }
        }
        return k
    }
    return val ^ 0xA5A5_5A5A
}

/// Derives a 64-bit SX15 blinding mask for `val` avoiding 4-byte and 8-byte clear collisions.
export RxEmitter.Mask64For(mut self, val: u64): u64 {
    for _ in 0..64 {
        k := self.NextMask64()
        masked := val ^ k
        if k == 0 || masked == 0 || HasWin32Overlap(k, val) || HasWin32Overlap(masked, val) {
            continue
        }
        return k
    }
    return val ^ 0xA5A5_5A5A_5A5A_A5A5
}

RxEmitter.Mask64PairFor(mut self, a: u64, b: u64): u64 {
    for _ in 0..64 {
        k := self.NextMask64()
        if k == 0 {
            continue
        }
        if a != 0 && (HasWin32Overlap(k, a) || HasWin32Overlap(a ^ k, a) || HasWin32Overlap(b ^ k, a)) {
            continue
        }
        if b != 0 && (HasWin32Overlap(k, b) || HasWin32Overlap(a ^ k, b) || HasWin32Overlap(b ^ k, b)) {
            continue
        }
        return k
    }
    return 0xA5A5_5A5A_5A5A_A5A5
}

RxEmitter.Mask32NoByte(mut self, b: u8): u32 {
    rep4 := u32(b) *% 0x0101_0101
    for _ in 0..64 {
        k := Trunc[u32](self.NextMask64())
        masked := rep4 ^ k
        if k == 0 || HasByte(k, b) || HasByte(masked, b) {
            continue
        }
        return k
    }
    return rep4 ^ 0x5A5A_5A5A
}

/// Allocates a new unbound code label.
export RxEmitter.NewLabel(mut self): masm_x64.Label {
    return self.enc.NewLabel()
}

/// Binds `l` to the current code offset.
export RxEmitter.Bind(mut self, l: masm_x64.Label) {
    self.enc.Bind(l)
}

/// Returns the current raw byte offset.
export RxEmitter.Offset(&self): int {
    return self.enc.Offset()
}

/// Returns the first sticky encoder fault, or `Fault.None` / `Fault.Finished`.
export RxEmitter.Failure(&self): masm_x64.Fault {
    return self.enc.Failure()
}

/// Finishes branch relaxation, pool layout, and fixups.
export RxEmitter.Finish(mut self): layout.CompileError!void {
    try self.enc.Finish()
}

/// Returns the finished bytes (code + pool + jump tables), or empty on failure.
export RxEmitter.Bytes(&self): []u8 {
    return self.enc.Bytes()
}

/// Returns the code length before the constant pool.
export RxEmitter.CodeLen(&self): int {
    return self.enc.CodeLen()
}

/// Returns the relocation records of the finished code object.
export RxEmitter.Relocs(&self): []masm_x64.Reloc {
    return self.enc.Relocs()
}

/// Emits the regex prologue (`[endbr64]`, `push rbp`, `mov rbp, rsp`, `push desc`, `sub rsp, frame_size`,
/// callee-saved spills, and ABI argument normalization). Returns `(frame_size, body_offset)`.
export RxEmitter.EmitPrologue(mut self, abi: Abi, code_index: u32, ibt: bool): (frame_size: int, body_offset: int) {
    if ibt {
        self.enc.Endbr64()
    }
    self.enc.PushR(masm_x64.Gpr.Rbp)
    self.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rbp, masm_x64.Gpr.Rsp)
    desc := (layout.FrameKindRegex << Trunc[u32](layout.DescriptorKindShift)) | (code_index & layout.DescriptorIndexMask)
    self.enc.PushImm32(masm_x64.RelocKind.Imm32CodeObject, Trunc[i32](desc))
    fs := if abi == Abi.Win64 { Win64FrameSize } else { SysVFrameSize }
    self.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rsp, fs)

    // Save callee-saved GPRs in fixed slots below the descriptor.
    self.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, FrameSlotRbx), masm_x64.Gpr.Rbx)
    self.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, FrameSlotR12), masm_x64.Gpr.R12)
    self.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, FrameSlotR13), masm_x64.Gpr.R13)
    self.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, FrameSlotR14), masm_x64.Gpr.R14)
    self.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, FrameSlotR15), masm_x64.Gpr.R15)
    if abi == Abi.Win64 {
        self.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, FrameSlotRdi), masm_x64.Gpr.Rdi)
        self.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, FrameSlotRsi), masm_x64.Gpr.Rsi)
        // Win64: rcx=b_ptr, rdx=b_len, r8=start_loc, r9=state_ptr.
        self.enc.MovRR(masm_x64.Width.W64, RegInput, masm_x64.Gpr.Rcx)
        self.enc.MovRR(masm_x64.Width.W64, RegLen, masm_x64.Gpr.Rdx)
        self.enc.MovRR(masm_x64.Width.W64, RegState, masm_x64.Gpr.R9)
        self.enc.MovRR(masm_x64.Width.W64, RegLoc, masm_x64.Gpr.R8)
    } else {
        // SysV: rdi=b_ptr, rsi=b_len, rdx=start_loc, rcx=state_ptr.
        self.enc.MovRR(masm_x64.Width.W64, RegInput, masm_x64.Gpr.Rdi)
        self.enc.MovRR(masm_x64.Width.W64, RegLen, masm_x64.Gpr.Rsi)
        self.enc.MovRR(masm_x64.Width.W64, RegState, masm_x64.Gpr.Rcx)
        self.enc.MovRR(masm_x64.Width.W64, RegLoc, masm_x64.Gpr.Rdx)
    }
    // Load remaining step budget into RegBudget (`r15`).
    self.enc.MovRM(masm_x64.Width.W64, RegBudget, masm_x64.Mem.Plus(RegState, OffStateBudget))
    return (frame_size: Cast[int](fs), body_offset: self.enc.Offset())
}

/// Emits the regex epilogue: callee-saved restores, `lea rsp, [rbp]`, `pop rbp`, `ret`.
/// (`EmitSimdByteScan` is the sole 256-bit YMM emitter and already runs `vzeroupper` on every AVX2 exit.)
/// Returns the offset of the epilogue start.
export RxEmitter.EmitEpilogue(mut self, abi: Abi): int {
    off := self.enc.Offset()
    if abi == Abi.Win64 {
        self.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rsi, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, FrameSlotRsi))
        self.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, FrameSlotRdi))
    }
    self.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R15, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, FrameSlotR15))
    self.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R14, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, FrameSlotR14))
    self.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R13, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, FrameSlotR13))
    self.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R12, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, FrameSlotR12))
    self.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rbx, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, FrameSlotRbx))
    self.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rsp, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](layout.FrameCallerRbp)))
    self.enc.PopR(masm_x64.Gpr.Rbp)
    self.enc.Ret()
    return off
}

/// Emits a test that `byte [base + idx] == expected`; branches to `on_fail` if not equal.
export RxEmitter.EmitByteTest(mut self, base: masm_x64.Gpr, idx: masm_x64.Gpr, expected: u8, on_fail: masm_x64.Label) {
    self.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W8, masm_x64.Mem.Indexed(base, idx, masm_x64.Scale.S1, NoDisp), i32(expected))
    self.enc.JccRelax(masm_x64.Cond.Ne, on_fail)
}

/// Compares 32-bit `reg` against `imm` using `imm8` when `imm <= 127` and SX15-blinded `tmp` otherwise.
export RxEmitter.EmitCmpBlindedImm32(mut self, reg: masm_x64.Gpr, tmp: masm_x64.Gpr, imm: u32) {
    if imm <= 127 {
        self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, reg, Trunc[i32](imm))
        return
    }
    k := self.Mask32For(imm)
    self.enc.MovRI(masm_x64.Width.W32, tmp, Trunc[i32](imm ^ k))
    self.enc.AluRI(masm_x64.AluOp.Xor, masm_x64.Width.W32, tmp, Trunc[i32](k))
    self.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W32, reg, tmp)
}

/// Emits an unsigned range check `lo <= reg <= hi`; branches to `on_match` if inside the range.
/// Clobbers `tmp` when `lo > 127` or `hi > 127` (`tmp` must not equal `reg`).
export RxEmitter.EmitRangeTest(mut self, reg: masm_x64.Gpr, tmp: masm_x64.Gpr, lo: u32, hi: u32, on_match: masm_x64.Label) {
    if lo == hi {
        self.EmitCmpBlindedImm32(reg, tmp, lo)
        self.enc.JccRelax(masm_x64.Cond.E, on_match)
        return
    }
    miss := self.enc.NewLabel()
    self.EmitCmpBlindedImm32(reg, tmp, lo)
    self.enc.JccRelax(masm_x64.Cond.B, miss)
    self.EmitCmpBlindedImm32(reg, tmp, hi)
    self.enc.JccRelax(masm_x64.Cond.Be, on_match)
    self.enc.Bind(miss)
}

/// Emits a 128-bit ASCII class bitmap test (`u_reg < 128`) against SX15-blinded `[ascii_lo, ascii_hi]` in the pool.
/// Clobbers `tmp1` and `tmp2` (`tmp1` cannot be `u_reg`; `tmp2` cannot be `tmp1` or `u_reg`).
export RxEmitter.EmitAsciiBitmapTest(
    mut self,
    u_reg: masm_x64.Gpr,
    tmp1: masm_x64.Gpr,
    tmp2: masm_x64.Gpr,
    ascii_lo: u64,
    ascii_hi: u64,
    on_match: masm_x64.Label,
    on_miss: masm_x64.Label,
) {
    if ascii_lo == 0 && ascii_hi == 0 {
        self.enc.JmpRelax(on_miss)
        return
    }
    k := self.Mask64PairFor(ascii_lo, ascii_hi)
    bmp := self.enc.Const128(ascii_lo ^ k, ascii_hi ^ k)
    key := self.enc.Const64(k)
    self.enc.MovRR(masm_x64.Width.W32, tmp1, u_reg)
    self.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W32, tmp1, 6)
    self.enc.Lea(masm_x64.Width.W64, tmp2, masm_x64.Mem.Rip(bmp))
    self.enc.MovRM(masm_x64.Width.W64, tmp2, masm_x64.Mem.Indexed(tmp2, tmp1, masm_x64.Scale.S8, NoDisp))
    self.enc.AluRM(masm_x64.AluOp.Xor, masm_x64.Width.W64, tmp2, masm_x64.Mem.Rip(key))
    self.enc.BtRR(masm_x64.Width.W64, tmp2, u_reg)
    self.enc.JccRelax(masm_x64.Cond.B, on_match)
    self.enc.JmpRelax(on_miss)
}

/// Emits a 256-bit byte-class bitmap test (`u_reg < 256`) stored SX15-blinded via `Const256` in the constant pool.
/// Clobbers `tmp1` and `tmp2`.
export RxEmitter.EmitClassBitmap256Test(
    mut self,
    u_reg: masm_x64.Gpr,
    tmp1: masm_x64.Gpr,
    tmp2: masm_x64.Gpr,
    words: [4]u64,
    on_match: masm_x64.Label,
    on_miss: masm_x64.Label,
) {
    self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, u_reg, 256)
    self.enc.JccRelax(masm_x64.Cond.Ae, on_miss)
    k := self.NextMask64()
    masked: [4]u64 = [words[0] ^ k, words[1] ^ k, words[2] ^ k, words[3] ^ k]
    bmp := self.enc.Const256(masked)
    key := self.enc.Const64(k)
    self.enc.MovRR(masm_x64.Width.W32, tmp1, u_reg)
    self.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W32, tmp1, 6)
    self.enc.Lea(masm_x64.Width.W64, tmp2, masm_x64.Mem.Rip(bmp))
    self.enc.MovRM(masm_x64.Width.W64, tmp2, masm_x64.Mem.Indexed(tmp2, tmp1, masm_x64.Scale.S8, NoDisp))
    self.enc.AluRM(masm_x64.AluOp.Xor, masm_x64.Width.W64, tmp2, masm_x64.Mem.Rip(key))
    self.enc.BtRR(masm_x64.Width.W64, tmp2, u_reg)
    self.enc.JccRelax(masm_x64.Cond.B, on_match)
    self.enc.JmpRelax(on_miss)
}

/// Emits a SIMD byte scan for `target` in `base_reg[pos_reg .. limit_reg)`, advancing `pos_reg`.
/// Uses AVX2 (`vpcmpeqb`/`vpmovmskb` + `vzeroupper`) when `Avx2` is in `features`, else SSE2 (`pcmpeqb`/`pmovmskb`).
/// Branches to `on_found` with `pos_reg` at the matched byte, or `on_miss` with `pos_reg == limit_reg`.
/// Clobbers `rax`, `rcx`, `xmm0`, `xmm1`. `pos_reg` and `limit_reg` must not be `rax` or `rcx`.
export RxEmitter.EmitSimdByteScan(
    mut self,
    target: u8,
    base_reg: masm_x64.Gpr,
    pos_reg: masm_x64.Gpr,
    limit_reg: masm_x64.Gpr,
    on_found: masm_x64.Label,
    on_miss: masm_x64.Label,
) {
    self.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, pos_reg, limit_reg)
    self.enc.JccRelax(masm_x64.Cond.Ae, on_miss)

    rep4 := u32(target) *% 0x0101_0101
    k32 := self.Mask32NoByte(target)
    use_avx2 := self.features.Has(cpu.Feature.Avx2)
    vec_loop := self.enc.NewLabel()
    vec_hit := self.enc.NewLabel()
    tail_loop := self.enc.NewLabel()
    tail_step := self.enc.NewLabel()

    if use_avx2 {
        short_scan := self.enc.NewLabel()
        short_scan_ready := self.enc.NewLabel()
        short_hit := self.enc.NewLabel()
        short_done_miss := self.enc.NewLabel()

        // Length gate BEFORE touching YMM: `< 32` bytes never runs 256-bit broadcast or `vzeroupper` .
        self.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, limit_reg)
        self.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rcx, pos_reg)
        self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, 32)
        self.enc.JccRelax(masm_x64.Cond.B, short_scan)

        self.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](rep4 ^ k32))
        self.enc.AluRI(masm_x64.AluOp.Xor, masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](k32))
        self.enc.VmovdXR(masm_x64.Width.W32, masm_x64.Xmm.X0, masm_x64.Gpr.Rax)
        self.enc.VbroadcastRR(masm_x64.VecBcast.Vpbroadcastd, masm_x64.VecLen.L256, masm_x64.Xmm.X0, masm_x64.Xmm.X0)

        self.enc.Bind(vec_loop)
        self.enc.VexLoad(masm_x64.VecMove.Movdqu, masm_x64.VecLen.L256, masm_x64.Xmm.X1, masm_x64.Mem.Indexed(base_reg, pos_reg, masm_x64.Scale.S1, NoDisp))
        self.enc.VexRRR(masm_x64.VecOp.Pcmpeqb, masm_x64.VecLen.L256, masm_x64.Xmm.X1, masm_x64.Xmm.X1, masm_x64.Xmm.X0)
        self.enc.VmovmskRX(masm_x64.VecMask.Pmovmskb, masm_x64.VecLen.L256, masm_x64.Gpr.Rax, masm_x64.Xmm.X1)
        self.enc.TestRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
        self.enc.JccRelax(masm_x64.Cond.Ne, vec_hit)
        self.enc.AluRI(masm_x64.AluOp.Add, masm_x64.Width.W64, pos_reg, 32)
        self.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, limit_reg)
        self.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rcx, pos_reg)
        self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, 32)
        self.enc.JccRelax(masm_x64.Cond.Ae, vec_loop)

        self.enc.Bind(tail_loop)
        self.enc.Vzeroupper()
        // `vzeroupper` preserves low 128 bits of `xmm0`; handle 16..31 tail bytes via VEX-128 without scalar looping.
        self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, 16)
        self.enc.JccRelax(masm_x64.Cond.Ae, short_scan_ready)
        self.enc.JmpRelax(tail_step)

        self.enc.Bind(vec_hit)
        self.enc.ScanRR(masm_x64.ScanOp.Bsf, masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
        self.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, pos_reg, masm_x64.Gpr.Rax)
        self.enc.Vzeroupper()
        self.enc.JmpRelax(on_found)

        // Short path (`rcx < 32`, YMM clean): VEX-128 (`L128`, never dirties YMM -> zero `vzeroupper`) for `16..31` bytes,
        // overlapping last 16B load `[limit_reg - 16 .. limit_reg)` (always inside `[pos_reg .. limit_reg)`), scalar for `< 16`.
        self.enc.Bind(short_scan)
        self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, 16)
        self.enc.JccRelax(masm_x64.Cond.B, tail_step)
        self.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](rep4 ^ k32))
        self.enc.AluRI(masm_x64.AluOp.Xor, masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](k32))
        self.enc.VmovdXR(masm_x64.Width.W32, masm_x64.Xmm.X0, masm_x64.Gpr.Rax)
        self.enc.VbroadcastRR(masm_x64.VecBcast.Vpbroadcastd, masm_x64.VecLen.L128, masm_x64.Xmm.X0, masm_x64.Xmm.X0)

        self.enc.Bind(short_scan_ready)
        self.enc.VexLoad(masm_x64.VecMove.Movdqu, masm_x64.VecLen.L128, masm_x64.Xmm.X1, masm_x64.Mem.Indexed(base_reg, pos_reg, masm_x64.Scale.S1, NoDisp))
        self.enc.VexRRR(masm_x64.VecOp.Pcmpeqb, masm_x64.VecLen.L128, masm_x64.Xmm.X1, masm_x64.Xmm.X1, masm_x64.Xmm.X0)
        self.enc.VmovmskRX(masm_x64.VecMask.Pmovmskb, masm_x64.VecLen.L128, masm_x64.Gpr.Rax, masm_x64.Xmm.X1)
        self.enc.TestRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
        self.enc.JccRelax(masm_x64.Cond.Ne, short_hit)
        self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, 16)
        self.enc.JccRelax(masm_x64.Cond.E, short_done_miss)
        self.enc.Lea(masm_x64.Width.W64, pos_reg, masm_x64.Mem.Plus(limit_reg, -SimdShortVecBytes))
        self.enc.VexLoad(masm_x64.VecMove.Movdqu, masm_x64.VecLen.L128, masm_x64.Xmm.X1, masm_x64.Mem.Indexed(base_reg, pos_reg, masm_x64.Scale.S1, NoDisp))
        self.enc.VexRRR(masm_x64.VecOp.Pcmpeqb, masm_x64.VecLen.L128, masm_x64.Xmm.X1, masm_x64.Xmm.X1, masm_x64.Xmm.X0)
        self.enc.VmovmskRX(masm_x64.VecMask.Pmovmskb, masm_x64.VecLen.L128, masm_x64.Gpr.Rax, masm_x64.Xmm.X1)
        self.enc.TestRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
        self.enc.JccRelax(masm_x64.Cond.Ne, short_hit)

        self.enc.Bind(short_done_miss)
        self.enc.MovRR(masm_x64.Width.W64, pos_reg, limit_reg)
        self.enc.JmpRelax(on_miss)

        self.enc.Bind(short_hit)
        self.enc.ScanRR(masm_x64.ScanOp.Bsf, masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
        self.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, pos_reg, masm_x64.Gpr.Rax)
        self.enc.JmpRelax(on_found)
    } else {
        self.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, limit_reg)
        self.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rcx, pos_reg)
        self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, 16)
        self.enc.JccRelax(masm_x64.Cond.B, tail_step)
        self.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](rep4 ^ k32))
        self.enc.AluRI(masm_x64.AluOp.Xor, masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](k32))
        self.enc.MovdXR(masm_x64.Width.W32, masm_x64.Xmm.X0, masm_x64.Gpr.Rax)
        self.enc.SseShufRR(masm_x64.VecShuf.Pshufd, masm_x64.Xmm.X0, masm_x64.Xmm.X0, 0)
        self.enc.Bind(vec_loop)
        self.enc.SseLoad(masm_x64.VecMove.Movdqu, masm_x64.Xmm.X1, masm_x64.Mem.Indexed(base_reg, pos_reg, masm_x64.Scale.S1, NoDisp))
        self.enc.SseRR(masm_x64.VecOp.Pcmpeqb, masm_x64.Xmm.X1, masm_x64.Xmm.X0)
        self.enc.MovmskRX(masm_x64.VecMask.Pmovmskb, masm_x64.Gpr.Rax, masm_x64.Xmm.X1)
        self.enc.TestRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
        self.enc.JccRelax(masm_x64.Cond.Ne, vec_hit)
        self.enc.AluRI(masm_x64.AluOp.Add, masm_x64.Width.W64, pos_reg, 16)
        self.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, limit_reg)
        self.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rcx, pos_reg)
        self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, 16)
        self.enc.JccRelax(masm_x64.Cond.Ae, vec_loop)
        self.enc.JmpRelax(tail_loop)

        self.enc.Bind(vec_hit)
        self.enc.ScanRR(masm_x64.ScanOp.Bsf, masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
        self.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, pos_reg, masm_x64.Gpr.Rax)
        self.enc.JmpRelax(on_found)

        self.enc.Bind(tail_loop)
    }

    self.enc.Bind(tail_step)
    self.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, pos_reg, limit_reg)
    self.enc.JccRelax(masm_x64.Cond.Ae, on_miss)
    self.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W8, masm_x64.Mem.Indexed(base_reg, pos_reg, masm_x64.Scale.S1, NoDisp), i32(target))
    self.enc.JccRelax(masm_x64.Cond.E, on_found)
    self.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, pos_reg)
    self.enc.JmpRelax(tail_step)
}

/// Emits a backtrack-stack push of `(op_reg, idx_reg, loc_reg)`, jumping to `on_full` before mutating `stack_top`
/// if `stack_top >= stack_cap`. Clobbers `tmp1` and `tmp2`.
export RxEmitter.EmitStackPush(
    mut self,
    op_reg: masm_x64.Gpr,
    idx_reg: masm_x64.Gpr,
    loc_reg: masm_x64.Gpr,
    tmp1: masm_x64.Gpr,
    tmp2: masm_x64.Gpr,
    on_full: masm_x64.Label,
) {
    self.enc.MovRM(masm_x64.Width.W64, tmp1, masm_x64.Mem.Plus(RegState, OffStateStackTop))
    self.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W64, tmp1, masm_x64.Mem.Plus(RegState, OffStateStackCap))
    self.enc.JccRelax(masm_x64.Cond.Ae, on_full)
    self.enc.Lea(masm_x64.Width.W64, tmp2, masm_x64.Mem.Plus(tmp1, ByteOffOne))
    self.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStackTop), tmp2)
    self.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, tmp1, 4)
    self.enc.AluRM(masm_x64.AluOp.Add, masm_x64.Width.W64, tmp1, masm_x64.Mem.Plus(RegState, OffStateStackPtr))
    self.enc.MovMR(masm_x64.Width.W32, masm_x64.Mem.Plus(tmp1, OffEntryOp), op_reg)
    self.enc.MovMR(masm_x64.Width.W32, masm_x64.Mem.Plus(tmp1, OffEntryIdx), idx_reg)
    self.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(tmp1, OffEntryLoc), loc_reg)
}

/// Emits a backtrack-stack pop into `(op_reg, idx_reg, loc_reg)`, jumping to `on_empty` when `stack_top == 0`.
/// Clobbers `tmp1`.
export RxEmitter.EmitStackPop(
    mut self,
    op_reg: masm_x64.Gpr,
    idx_reg: masm_x64.Gpr,
    loc_reg: masm_x64.Gpr,
    tmp1: masm_x64.Gpr,
    on_empty: masm_x64.Label,
) {
    self.enc.MovRM(masm_x64.Width.W64, tmp1, masm_x64.Mem.Plus(RegState, OffStateStackTop))
    self.enc.TestRR(masm_x64.Width.W64, tmp1, tmp1)
    self.enc.JccRelax(masm_x64.Cond.E, on_empty)
    self.enc.StepR(masm_x64.StepOp.Dec, masm_x64.Width.W64, tmp1)
    self.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStackTop), tmp1)
    self.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, tmp1, 4)
    self.enc.AluRM(masm_x64.AluOp.Add, masm_x64.Width.W64, tmp1, masm_x64.Mem.Plus(RegState, OffStateStackPtr))
    self.enc.MovRM(masm_x64.Width.W32, op_reg, masm_x64.Mem.Plus(tmp1, OffEntryOp))
    self.enc.MovRM(masm_x64.Width.W32, idx_reg, masm_x64.Mem.Plus(tmp1, OffEntryIdx))
    self.enc.MovRM(masm_x64.Width.W64, loc_reg, masm_x64.Mem.Plus(tmp1, OffEntryLoc))
}

/// Emits step-budget decrement (`dec r15; js on_budget`) and optional `poll_ptr` interrupt test.
/// Clobbers `rax` when `check_poll_ptr` is true.
export RxEmitter.EmitPollCheck(
    mut self,
    on_budget: masm_x64.Label,
    on_interrupt: masm_x64.Label,
    check_poll_ptr: bool,
) {
    self.enc.StepR(masm_x64.StepOp.Dec, masm_x64.Width.W64, RegBudget)
    self.enc.JccRelax(masm_x64.Cond.S, on_budget)
    if check_poll_ptr {
        self.EmitInterruptTest(on_interrupt)
    }
}

/// Tests `[r14 + OffStatePollPtr]` when non-null and branches to `on_interrupt` if `*poll_ptr != 0`. Clobbers `rax`.
export RxEmitter.EmitInterruptTest(mut self, on_interrupt: masm_x64.Label) {
    ok := self.enc.NewLabel()
    self.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Plus(RegState, OffStatePollPtr))
    self.enc.TestRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
    self.enc.JccRelax(masm_x64.Cond.E, ok)
    self.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Mem.At(masm_x64.Gpr.Rax), 0)
    self.enc.JccRelax(masm_x64.Cond.Ne, on_interrupt)
    self.enc.Bind(ok)
}
