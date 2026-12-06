// Why: Provides a safe x86-64 emulator (`RxCpu`) covering integer, SSE2, and AVX2 instructions to test compiled regex machine code differentially without making code executable.
// What: `RxHalt`, `RxCpu`, `EmuCheckFailed`, `RunEmuError`, `JitExecOutcome`, `RunCompiled`, and `RunCompiledMode`.
// How: Enforces Win64 and SysV ABI invariants, stack/memory bounds, `endbr64` IBT targets, zero-`call` execution, and `vzeroupper` cleanliness while relocating the subject buffer on every yield/resume cycle.

import oct_exec.regex
import oct_object.string

const AddrCodeBase: u64 = 0x0001_0000_0000
const AddrStackBase: u64 = 0x0002_0000_0000
const NativeStackSize: int = 4096
const AddrInputA: u64 = 0x0003_0000_0000
const AddrInputB: u64 = 0x0003_8000_0000
const AddrStateBase: u64 = 0x0004_0000_0000
const MatchStateBytes: int = 112
const AddrBtBase: u64 = 0x0005_0000_0000
const AddrValsBase: u64 = 0x0006_0000_0000
const AddrPollBase: u64 = 0x0007_0000_0000
const ReturnSentinel: u64 = 0xFFFF_FFFF_FFFF_FFFE

enum RxHalt: u8 {
    Running
    Ret
    BadMem
    BadOp
    ForbiddenCall
    StepTimeout
    DirtyYmm
    MissingEndbr
    BadAlign
    BadAbi
}

view struct RxCpu {
    r: [16]u64
    ymm: [16][32]u8
    ymm_dirty: bool
    cf: bool
    zf: bool
    sf: bool
    of: bool
    pc: u64
    halt: RxHalt
    insns: u64
    code: []u8
    exec_len: int
    require_ibt: bool
    stack: mut []u8
    input: []u8
    input_base: u64
    state: mut []u8
    bt: mut []u8
    vals: mut []u8
    poll: mut []u8
    desc_seen: u32
    max_rsp_drop: u64
}

RxCpu.New(
    a: &Arena,
    code: []u8,
    input: []u8,
    input_base: u64,
    bt: mut []u8,
    vals: mut []u8,
    poll: mut []u8,
): OutOfMemory!RxCpu from a, code, input, bt, vals, poll {
    var stk := try a.Slice[u8](NativeStackSize)
    var st := try a.Slice[u8](MatchStateBytes)
    var cpu := RxCpu(
        r: [0; 16],
        ymm: [[0; 32]; 16],
        ymm_dirty: false,
        cf: false,
        zf: false,
        sf: false,
        of: false,
        pc: AddrCodeBase,
        halt: RxHalt.Running,
        insns: 0,
        code: code,
        exec_len: code.Len(),
        require_ibt: false,
        stack: mut stk[..],
        input: input,
        input_base: input_base,
        state: mut st[..],
        bt: bt,
        vals: vals,
        poll: poll,
        desc_seen: 0,
        max_rsp_drop: 0,
    )
    init_rsp := AddrStackBase + Cast[u64](NativeStackSize) - 8
    cpu.r[4] = init_rsp
    cpu.WriteU64(init_rsp, ReturnSentinel)
    return cpu
}

RxCpu.ReadU8(mut self, addr: u64): u8 {
    if addr >= AddrCodeBase && addr - AddrCodeBase < Cast[u64](self.code.Len()) {
        return self.code[Cast[int](addr - AddrCodeBase)]
    }
    if addr >= AddrStackBase && addr - AddrStackBase < Cast[u64](self.stack.Len()) {
        return self.stack[Cast[int](addr - AddrStackBase)]
    }
    if addr >= self.input_base && addr - self.input_base < Cast[u64](self.input.Len()) {
        return self.input[Cast[int](addr - self.input_base)]
    }
    if addr >= AddrStateBase && addr - AddrStateBase < Cast[u64](self.state.Len()) {
        return self.state[Cast[int](addr - AddrStateBase)]
    }
    if addr >= AddrBtBase && addr - AddrBtBase < Cast[u64](self.bt.Len()) {
        return self.bt[Cast[int](addr - AddrBtBase)]
    }
    if addr >= AddrValsBase && addr - AddrValsBase < Cast[u64](self.vals.Len()) {
        return self.vals[Cast[int](addr - AddrValsBase)]
    }
    if addr >= AddrPollBase && addr - AddrPollBase < Cast[u64](self.poll.Len()) {
        return self.poll[Cast[int](addr - AddrPollBase)]
    }
    self.halt = RxHalt.BadMem
    return 0
}

RxCpu.WriteU8(mut self, addr: u64, v: u8) {
    if addr >= AddrStackBase && addr - AddrStackBase < Cast[u64](self.stack.Len()) {
        self.stack[Cast[int](addr - AddrStackBase)] = v
        return
    }
    if addr >= AddrStateBase && addr - AddrStateBase < Cast[u64](self.state.Len()) {
        self.state[Cast[int](addr - AddrStateBase)] = v
        return
    }
    if addr >= AddrBtBase && addr - AddrBtBase < Cast[u64](self.bt.Len()) {
        self.bt[Cast[int](addr - AddrBtBase)] = v
        return
    }
    if addr >= AddrValsBase && addr - AddrValsBase < Cast[u64](self.vals.Len()) {
        self.vals[Cast[int](addr - AddrValsBase)] = v
        return
    }
    self.halt = RxHalt.BadMem
}

RxCpu.ReadN(mut self, addr: u64, n: int): u64 {
    halt_before := self.halt
    var v: u64 = 0
    for i in 0..n {
        b := self.ReadU8(addr +% Cast[u64](i))
        if self.halt != halt_before {
            return 0
        }
        v |= u64(b) << Cast[u64](i * 8)
    }
    return v
}

RxCpu.WriteN(mut self, addr: u64, v: u64, n: int) {
    for i in 0..n {
        self.WriteU8(addr +% Cast[u64](i), Trunc[u8](v >> Cast[u64](i * 8)))
        if self.halt != RxHalt.Running {
            return
        }
    }
}

RxCpu.ReadU64(mut self, addr: u64): u64 { return self.ReadN(addr, 8) }
RxCpu.ReadU32(mut self, addr: u64): u32 { return Trunc[u32](self.ReadN(addr, 4)) }
RxCpu.WriteU64(mut self, addr: u64, v: u64) { self.WriteN(addr, v, 8) }
RxCpu.WriteU32(mut self, addr: u64, v: u32) { self.WriteN(addr, u64(v), 4) }

RxCpu.Fetch8(mut self): u8 {
    if self.pc < AddrCodeBase || self.pc - AddrCodeBase >= Cast[u64](self.exec_len) {
        self.halt = RxHalt.BadMem
        return 0
    }
    b := self.code[Cast[int](self.pc - AddrCodeBase)]
    self.pc +%= 1
    return b
}

RxCpu.HasEndbr64At(mut self, addr: u64): bool {
    if addr < AddrCodeBase || addr - AddrCodeBase + 4 > Cast[u64](self.exec_len) {
        return false
    }
    off := Cast[int](addr - AddrCodeBase)
    return self.code[off] == 0xF3 && self.code[off + 1] == 0x0F && self.code[off + 2] == 0x1E && self.code[off + 3] == 0xFA
}

RxCpu.FetchLe(mut self, n: int): i64 {
    var u: u64 = 0
    for i in 0..n {
        u |= u64(self.Fetch8()) << Cast[u64](i * 8)
    }
    if n == 1 { return i64(Trunc[i8](u)) }
    if n == 2 { return i64(Trunc[i16](u)) }
    if n == 4 { return i64(Trunc[i32](u)) }
    return Trunc[i64](u)
}

EmuMask(bytes: int): u64 {
    if bytes == 1 { return 0xFF }
    if bytes == 2 { return 0xFFFF }
    if bytes == 4 { return 0xFFFF_FFFF }
    return 0xFFFF_FFFF_FFFF_FFFF
}

RxCpu.ReadReg(&self, r: int, bytes: int, rex_present: bool): u64 {
    if bytes == 1 && !rex_present && r >= 4 && r < 8 {
        return (self.r[r - 4] >> 8) & 0xFF
    }
    return self.r[r] & EmuMask(bytes)
}

RxCpu.WriteReg(mut self, r: int, v: u64, bytes: int, rex_present: bool) {
    m := EmuMask(bytes)
    if bytes == 4 || bytes == 8 {
        self.r[r] = v & m
    } else if bytes == 1 && !rex_present && r >= 4 && r < 8 {
        hi := (v & 0xFF) << 8
        self.r[r - 4] = (self.r[r - 4] & ~u64(0xFF00)) | hi
    } else {
        self.r[r] = (self.r[r] & ~m) | (v & m)
    }
}

RxCpu.Cond(&self, cc: u8): bool {
    t := match cc >> 1 {
        0 { self.of }
        1 { self.cf }
        2 { self.zf }
        3 { self.cf || self.zf }
        4 { self.sf }
        6 { self.sf != self.of }
        7 { self.zf || self.sf != self.of }
        _ { false }
    }
    return if (cc & 1) == 0 { t } else { !t }
}

RxCpu.Alu(mut self, op: u8, a0: u64, b0: u64, bytes: int): u64 {
    m := EmuMask(bytes)
    top: u64 = Cast[u64](bytes * 8 - 1)
    a := a0 & m
    b := b0 & m
    var res: u64 = 0
    self.cf = false
    self.of = false
    match op {
        0 {
            res = (a +% b) & m
            self.cf = res < a
            self.of = (((a ^ res) & (b ^ res)) >> top) & 1 == 1
        }
        1 { res = a | b }
        4 { res = a & b }
        6 { res = a ^ b }
        _ {
            res = (a -% b) & m
            self.cf = a < b
            self.of = (((a ^ b) & (a ^ res)) >> top) & 1 == 1
        }
    }
    self.zf = res == 0
    self.sf = (res >> top) & 1 == 1
    return res
}

struct EmuModRm {
    reg: int
    is_reg: bool
    rm: int
    addr: u64
}

RxCpu.DecodeModRm(mut self, rex: u8): EmuModRm {
    m := self.Fetch8()
    md := m >> 6
    reg := Cast[int](((m >> 3) & 7) | ((rex & 4) << 1))
    if md == 3 {
        return EmuModRm(reg: reg, is_reg: true, rm: Cast[int]((m & 7) | ((rex & 1) << 3)), addr: 0)
    }
    var low := m & 7
    var addr: u64 = 0
    var has_sib := false
    if low == 4 {
        has_sib = true
        sib := self.Fetch8()
        ix := ((sib >> 3) & 7) | ((rex & 2) << 2)
        if ix != 4 {
            addr = self.r[Cast[int](ix)] << Cast[u64](sib >> 6)
        }
        low = sib & 7
    }
    if md == 0 && low == 5 && !has_sib {
        disp := self.FetchLe(4)
        addr = self.pc +% Trunc[u64](disp)
        return EmuModRm(reg: reg, is_reg: false, rm: -1, addr: addr)
    }
    if md == 0 && low == 5 && has_sib {
        disp := self.FetchLe(4)
        addr = addr +% Trunc[u64](disp)
        return EmuModRm(reg: reg, is_reg: false, rm: -1, addr: addr)
    }
    addr = addr +% self.r[Cast[int](low | ((rex & 1) << 3))]
    if md == 1 {
        addr = addr +% Trunc[u64](self.FetchLe(1))
    } else if md == 2 {
        addr = addr +% Trunc[u64](self.FetchLe(4))
    }
    return EmuModRm(reg: reg, is_reg: false, rm: 0, addr: addr)
}

RxCpu.ReadRm(mut self, rm: &EmuModRm, bytes: int, rex_present: bool): u64 {
    if rm.is_reg {
        return self.ReadReg(rm.rm, bytes, rex_present)
    }
    return self.ReadN(rm.addr, bytes)
}

RxCpu.WriteRm(mut self, rm: &EmuModRm, v: u64, bytes: int, rex_present: bool) {
    if rm.is_reg {
        self.WriteReg(rm.rm, v, bytes, rex_present)
        return
    }
    self.WriteN(rm.addr, v, bytes)
}

RxCpu.Run(mut self, max_insns: u64) {
    init_rsp := self.r[4]
    if self.require_ibt && !self.HasEndbr64At(self.pc) {
        self.halt = RxHalt.MissingEndbr
        return
    }
    for self.halt == RxHalt.Running {
        if self.insns >= max_insns {
            self.halt = RxHalt.StepTimeout
            return
        }
        if self.r[4] < AddrStackBase {
            self.halt = RxHalt.BadMem
            return
        }
        if self.r[4] < init_rsp {
            drop := init_rsp - self.r[4]
            if drop > self.max_rsp_drop {
                self.max_rsp_drop = drop
            }
        }
        self.Step()
        self.insns += 1
    }
}

RxCpu.Step(mut self) {
    var b := self.Fetch8()
    var p16 := false
    var pf2 := false
    var pf3 := false
    for {
        if b == 0x66 {
            p16 = true
            b = self.Fetch8()
        } else if b == 0xF2 {
            pf2 = true
            b = self.Fetch8()
        } else if b == 0xF3 {
            pf3 = true
            b = self.Fetch8()
        } else {
            break
        }
    }
    if pf3 && b == 0x0F && !p16 && !pf2 {
        b2 := self.Fetch8()
        if b2 == 0x1E {
            b3 := self.Fetch8()
            if b3 == 0xFA {
                return
            }
            self.halt = RxHalt.BadOp
            return
        }
        self.StepSse(p16, pf3, pf2, 0, false, b2)
        return
    }

    // VEX 2-byte / 3-byte prefixes.
    if b == 0xC5 && !p16 && !pf2 && !pf3 {
        v1 := self.Fetch8()
        if v1 == 0xF8 {
            op := self.Fetch8()
            if op == 0x77 {
                // vzeroupper
                for xi in 0..16 {
                    for bi in 16..32 {
                        self.ymm[xi][bi] = 0
                    }
                }
                self.ymm_dirty = false
                return
            }
            self.halt = RxHalt.BadOp
            return
        }
        r_bit := ((v1 >> 7) & 1) ^ 1
        vvvv := ((~v1) >> 3) & 15
        l256 := (v1 & 4) != 0
        pp := v1 & 3
        op := self.Fetch8()
        self.StepVex(pp, 1, false, l256, r_bit, 0, 0, vvvv, op)
        return
    }
    if b == 0xC4 && !p16 && !pf2 && !pf3 {
        v1 := self.Fetch8()
        v2 := self.Fetch8()
        r_bit := ((v1 >> 7) & 1) ^ 1
        x_bit := ((v1 >> 6) & 1) ^ 1
        b_bit := ((v1 >> 5) & 1) ^ 1
        mm := v1 & 0x1F
        w_bit := (v2 & 0x80) != 0
        vvvv := ((~v2) >> 3) & 15
        l256 := (v2 & 4) != 0
        pp := v2 & 3
        op := self.Fetch8()
        self.StepVex(pp, mm, w_bit, l256, r_bit, x_bit, b_bit, vvvv, op)
        return
    }

    var rex: u8 = 0
    var rex_present := false
    if b >= 0x40 && b <= 0x4F {
        rex = b
        rex_present = true
        b = self.Fetch8()
    }

    // SSE legacy (0F ... with optional 66/F3 prefix).
    if b == 0x0F && (p16 || pf3 || pf2) {
        op2 := self.Fetch8()
        self.StepSse(p16, pf3, pf2, rex, rex_present, op2)
        return
    }

    w64 := (rex & 8) != 0
    bytes := if w64 { 8 } else if p16 { 2 } else { 4 }

    if b == 0x0F {
        self.Step0F(rex, bytes, rex_present)
        return
    }
    if b == 0xC3 {
        ret_addr := self.ReadU64(self.r[4])
        if self.halt != RxHalt.Running {
            return
        }
        self.r[4] = self.r[4] +% 8
        self.pc = ret_addr
        if ret_addr == ReturnSentinel {
            if self.ymm_dirty {
                self.halt = RxHalt.DirtyYmm
                return
            }
            self.halt = RxHalt.Ret
        }
        return
    }
    if b == 0xE8 {
        self.halt = RxHalt.ForbiddenCall
        return
    }
    if b >= 0x50 && b <= 0x57 {
        reg := Cast[int]((b & 7) | ((rex & 1) << 3))
        self.r[4] = self.r[4] -% 8
        self.WriteU64(self.r[4], self.r[reg])
        return
    }
    if b >= 0x58 && b <= 0x5F {
        reg := Cast[int]((b & 7) | ((rex & 1) << 3))
        v := self.ReadU64(self.r[4])
        self.r[4] = self.r[4] +% 8
        self.r[reg] = v
        return
    }
    if b == 0x68 || b == 0x6A {
        imm := self.FetchLe(if b == 0x6A { 1 } else { 4 })
        self.r[4] = self.r[4] -% 8
        self.WriteU64(self.r[4], Trunc[u64](imm))
        // Record `FrameKindRegex` descriptor push below caller rbp (`[rbp - 8]`).
        if self.r[4] == self.r[5] -% 8 {
            self.desc_seen = Trunc[u32](imm)
        }
        return
    }
    if b == 0xEB || (b >= 0x70 && b <= 0x7F) {
        d := self.FetchLe(1)
        if b == 0xEB || self.Cond(b & 15) {
            self.pc = self.pc +% Trunc[u64](d)
        }
        return
    }
    if b == 0xE9 {
        d := self.FetchLe(4)
        self.pc = self.pc +% Trunc[u64](d)
        return
    }
    if b >= 0xB0 && b <= 0xB7 {
        reg := Cast[int]((b & 7) | ((rex & 1) << 3))
        imm := self.FetchLe(1)
        self.WriteReg(reg, Trunc[u64](imm), 1, rex_present)
        return
    }
    if b >= 0xB8 && b <= 0xBF {
        reg := Cast[int]((b & 7) | ((rex & 1) << 3))
        imm := self.FetchLe(bytes)
        self.WriteReg(reg, Trunc[u64](imm), bytes, rex_present)
        return
    }
    if b < 0x40 && ((b & 7) == 4 || (b & 7) == 5) {
        op := b >> 3
        w := if (b & 1) == 0 { 1 } else { bytes }
        imm := self.FetchLe(if w == 8 { 4 } else { w })
        lhs := self.ReadReg(0, w, rex_present)
        res := self.Alu(op, lhs, Trunc[u64](imm), w)
        if op != 7 {
            self.WriteReg(0, res, w, rex_present)
        }
        return
    }
    if b == 0xA8 || b == 0xA9 {
        w := if b == 0xA8 { 1 } else { bytes }
        imm := self.FetchLe(if w == 8 { 4 } else { w })
        lhs := self.ReadReg(0, w, rex_present)
        _ = self.Alu(4, lhs, Trunc[u64](imm), w)
        return
    }

    rm := self.DecodeModRm(rex)
    if self.halt != RxHalt.Running {
        return
    }
    if b == 0x8D {
        self.WriteReg(rm.reg, rm.addr, bytes, rex_present)
        return
    }
    if b == 0x63 && w64 {
        v := self.ReadRm(&rm, 4, rex_present)
        self.r[rm.reg] = Trunc[u64](i64(Trunc[i32](v)))
        return
    }
    if b == 0x88 || b == 0x89 {
        w := if b == 0x88 { 1 } else { bytes }
        v := self.ReadReg(rm.reg, w, rex_present)
        self.WriteRm(&rm, v, w, rex_present)
        return
    }
    if b == 0x8A || b == 0x8B {
        w := if b == 0x8A { 1 } else { bytes }
        v := self.ReadRm(&rm, w, rex_present)
        self.WriteReg(rm.reg, v, w, rex_present)
        return
    }
    if b < 0x40 && (b & 7) <= 3 {
        op := b >> 3
        w := if (b & 1) == 0 { 1 } else { bytes }
        dir_reg_dst := (b & 2) != 0
        a := if dir_reg_dst { self.ReadReg(rm.reg, w, rex_present) } else { self.ReadRm(&rm, w, rex_present) }
        bv := if dir_reg_dst { self.ReadRm(&rm, w, rex_present) } else { self.ReadReg(rm.reg, w, rex_present) }
        res := self.Alu(op, a, bv, w)
        if op != 7 {
            if dir_reg_dst {
                self.WriteReg(rm.reg, res, w, rex_present)
            } else {
                self.WriteRm(&rm, res, w, rex_present)
            }
        }
        return
    }
    if b == 0x80 || b == 0x81 || b == 0x83 {
        w := if b == 0x80 { 1 } else { bytes }
        imm_len := if b == 0x83 { 1 } else if w == 8 { 4 } else { w }
        imm := self.FetchLe(imm_len)
        op := Trunc[u8](Cast[u64](rm.reg) & 7)
        a := self.ReadRm(&rm, w, rex_present)
        res := self.Alu(op, a, Trunc[u64](imm), w)
        if op != 7 {
            self.WriteRm(&rm, res, w, rex_present)
        }
        return
    }
    if b == 0x84 || b == 0x85 {
        w := if b == 0x84 { 1 } else { bytes }
        lhs := self.ReadRm(&rm, w, rex_present)
        rhs := self.ReadReg(rm.reg, w, rex_present)
        _ = self.Alu(4, lhs, rhs, w)
        return
    }
    if b == 0xF6 || b == 0xF7 {
        w := if b == 0xF6 { 1 } else { bytes }
        if (rm.reg & 7) == 0 {
            imm := self.FetchLe(if w == 8 { 4 } else { w })
            _ = self.Alu(4, self.ReadRm(&rm, w, rex_present), Trunc[u64](imm), w)
            return
        }
        self.halt = RxHalt.BadOp
        return
    }
    if b == 0xC6 || b == 0xC7 {
        w := if b == 0xC6 { 1 } else { bytes }
        imm := self.FetchLe(if w == 8 { 4 } else { w })
        self.WriteRm(&rm, Trunc[u64](imm), w, rex_present)
        return
    }
    if b == 0xC0 || b == 0xC1 || b == 0xD0 || b == 0xD1 {
        w := if b == 0xC0 || b == 0xD0 { 1 } else { bytes }
        cnt_raw := if b == 0xD0 || b == 0xD1 { 1 } else { Cast[int](self.Fetch8()) }
        mask: u64 = if w == 8 { 63 } else { 31 }
        cnt := Cast[u64](cnt_raw) & mask
        v := self.ReadRm(&rm, w, rex_present)
        d := rm.reg & 7
        var res := v
        if d == 4 {
            res = v << cnt
        } else if d == 5 {
            res = (v & EmuMask(w)) >> cnt
        } else if d == 7 {
            if w == 8 {
                res = Trunc[u64](Trunc[i64](v) >> Cast[i64](cnt))
            } else {
                res = Trunc[u64](i64(Trunc[i32](v) >> Cast[i32](cnt)))
            }
        } else {
            self.halt = RxHalt.BadOp
            return
        }
        self.WriteRm(&rm, res, w, rex_present)
        return
    }
    if b == 0xFE || b == 0xFF {
        d := rm.reg & 7
        if b == 0xFF && (d == 2 || d == 3) {
            self.halt = RxHalt.ForbiddenCall
            return
        }
        if b == 0xFF && d == 4 {
            target := self.ReadRm(&rm, 8, rex_present)
            if self.halt != RxHalt.Running {
                return
            }
            if self.require_ibt && !self.HasEndbr64At(target) {
                self.halt = RxHalt.MissingEndbr
                return
            }
            self.pc = target
            return
        }
        w := if b == 0xFE { 1 } else { bytes }
        v := self.ReadRm(&rm, w, rex_present)
        old_cf := self.cf
        res := if d == 0 {
            self.Alu(0, v, 1, w)
        } else if d == 1 {
            self.Alu(5, v, 1, w)
        } else {
            self.halt = RxHalt.BadOp
            return
        }
        self.cf = old_cf
        self.WriteRm(&rm, res, w, rex_present)
        return
    }
    self.halt = RxHalt.BadOp
}

RxCpu.Step0F(mut self, rex: u8, bytes: int, rex_present: bool) {
    op := self.Fetch8()
    if op >= 0x80 && op <= 0x8F {
        d := self.FetchLe(4)
        if self.Cond(op & 15) {
            self.pc = self.pc +% Trunc[u64](d)
        }
        return
    }
    rm := self.DecodeModRm(rex)
    if self.halt != RxHalt.Running {
        return
    }
    if op >= 0x40 && op <= 0x4F {
        src := self.ReadRm(&rm, bytes, rex_present)
        if self.Cond(op & 15) {
            self.WriteReg(rm.reg, src, bytes, rex_present)
        }
        return
    }
    if op == 0xB6 || op == 0xB7 {
        sw := if op == 0xB6 { 1 } else { 2 }
        v := self.ReadRm(&rm, sw, rex_present)
        self.WriteReg(rm.reg, v & EmuMask(sw), bytes, rex_present)
        return
    }
    if op == 0xA3 {
        bit_mask: u64 = if bytes == 8 { 63 } else if bytes == 4 { 31 } else { 15 }
        bit := self.ReadReg(rm.reg, bytes, rex_present) & bit_mask
        val := self.ReadRm(&rm, bytes, rex_present)
        self.cf = ((val >> bit) & 1) != 0
        return
    }
    if op == 0xBC {
        src := self.ReadRm(&rm, bytes, rex_present) & EmuMask(bytes)
        if src == 0 {
            self.zf = true
            return
        }
        self.zf = false
        var idx: u64 = 0
        for ((src >> idx) & 1) == 0 {
            idx += 1
        }
        self.WriteReg(rm.reg, idx, bytes, rex_present)
        return
    }
    self.halt = RxHalt.BadOp
}

RxCpu.StepSse(mut self, p16: bool, pf3: bool, pf2: bool, rex: u8, rex_present: bool, op: u8) {
    _ = pf2
    if self.ymm_dirty {
        self.halt = RxHalt.DirtyYmm
        return
    }
    rm := self.DecodeModRm(rex)
    if self.halt != RxHalt.Running {
        return
    }
    if (p16 || pf3) && op == 0x6F {
        // movdqa / movdqu xmm, xmm/[m]
        if p16 && !pf3 && !rm.is_reg && (rm.addr & 15) != 0 {
            self.halt = RxHalt.BadAlign
            return
        }
        for i in 0..16 {
            self.ymm[rm.reg][i] = if rm.is_reg { self.ymm[rm.rm][i] } else { self.ReadU8(rm.addr +% Cast[u64](i)) }
        }
        return
    }
    if p16 && !pf3 && op == 0x6E {
        // movd/movq xmm, r/m
        w := if (rex & 8) != 0 { 8 } else { 4 }
        v := self.ReadRm(&rm, w, rex_present)
        if self.halt != RxHalt.Running {
            return
        }
        for i in 0..16 {
            self.ymm[rm.reg][i] = if i < w { Trunc[u8](v >> Cast[u64](i * 8)) } else { 0 }
        }
        return
    }
    if p16 && !pf3 && op == 0x70 {
        // pshufd xmm, xmm/[m], imm8
        if !rm.is_reg && (rm.addr & 15) != 0 {
            self.halt = RxHalt.BadAlign
            return
        }
        var src_bytes: [16]u8 = [0; 16]
        for i in 0..16 {
            src_bytes[i] = if rm.is_reg { self.ymm[rm.rm][i] } else { self.ReadU8(rm.addr +% Cast[u64](i)) }
        }
        if self.halt != RxHalt.Running {
            return
        }
        imm := self.Fetch8()
        if self.halt != RxHalt.Running {
            return
        }
        for lane in 0..4 {
            sel := Cast[int]((imm >> Cast[u8](lane * 2)) & 3)
            for k in 0..4 {
                self.ymm[rm.reg][lane * 4 + k] = src_bytes[sel * 4 + k]
            }
        }
        return
    }
    if p16 && op == 0x74 {
        // pcmpeqb xmm, xmm/m
        for i in 0..16 {
            rhs := if rm.is_reg { self.ymm[rm.rm][i] } else { self.ReadU8(rm.addr +% Cast[u64](i)) }
            self.ymm[rm.reg][i] = if self.ymm[rm.reg][i] == rhs { 0xFF } else { 0 }
        }
        return
    }
    if p16 && op == 0xD7 && rm.is_reg {
        // pmovmskb r32, xmm
        var mask: u32 = 0
        for i in 0..16 {
            if (self.ymm[rm.rm][i] & 0x80) != 0 {
                mask |= u32(1) << Cast[u32](i)
            }
        }
        self.r[rm.reg] = u64(mask)
        return
    }
    self.halt = RxHalt.BadOp
}

RxCpu.StepVex(
    mut self,
    pp: u8,
    mm: u8,
    w_bit: bool,
    l256: bool,
    r_bit: u8,
    x_bit: u8,
    b_bit: u8,
    vvvv: u8,
    op: u8,
) {
    rex := (r_bit << 2) | (x_bit << 1) | b_bit
    rm := self.DecodeModRm(rex)
    if self.halt != RxHalt.Running {
        return
    }
    nbytes := if l256 { 32 } else { 16 }
    if l256 {
        self.ymm_dirty = true
    }
    if mm == 2 && pp == 1 && op == 0x58 {
        // vpbroadcastd dst, xmm/[m32]
        var dword_bytes: [4]u8 = [0; 4]
        if rm.is_reg {
            for k in 0..4 {
                dword_bytes[k] = self.ymm[rm.rm][k]
            }
        } else {
            v := self.ReadN(rm.addr, 4)
            if self.halt != RxHalt.Running {
                return
            }
            for k in 0..4 {
                dword_bytes[k] = Trunc[u8](v >> Cast[u64](k * 8))
            }
        }
        for i in 0..nbytes {
            self.ymm[rm.reg][i] = dword_bytes[i & 3]
        }
        if !l256 {
            for i in 16..32 {
                self.ymm[rm.reg][i] = 0
            }
        }
        return
    }
    if mm != 1 {
        self.halt = RxHalt.BadOp
        return
    }
    if op == 0x6E && pp == 1 && !l256 {
        // vmovd / vmovq xmm, r/m
        w := if w_bit { 8 } else { 4 }
        v := self.ReadRm(&rm, w, true)
        if self.halt != RxHalt.Running {
            return
        }
        for i in 0..16 {
            self.ymm[rm.reg][i] = if i < w { Trunc[u8](v >> Cast[u64](i * 8)) } else { 0 }
        }
        for i in 16..32 {
            self.ymm[rm.reg][i] = 0
        }
        return
    }
    if op == 0x6F && (pp == 1 || pp == 2) {
        // vmovdqa / vmovdqu
        if pp == 1 && !rm.is_reg && (rm.addr & Cast[u64](nbytes - 1)) != 0 {
            self.halt = RxHalt.BadAlign
            return
        }
        for i in 0..nbytes {
            self.ymm[rm.reg][i] = if rm.is_reg { self.ymm[rm.rm][i] } else { self.ReadU8(rm.addr +% Cast[u64](i)) }
        }
        if !l256 {
            for i in 16..32 {
                self.ymm[rm.reg][i] = 0
            }
        }
        return
    }
    if op == 0x74 && pp == 1 {
        // vpcmpeqb dst, vvvv, rm
        vi := Cast[int](vvvv)
        for i in 0..nbytes {
            rhs := if rm.is_reg { self.ymm[rm.rm][i] } else { self.ReadU8(rm.addr +% Cast[u64](i)) }
            self.ymm[rm.reg][i] = if self.ymm[vi][i] == rhs { 0xFF } else { 0 }
        }
        if !l256 {
            for i in 16..32 {
                self.ymm[rm.reg][i] = 0
            }
        }
        return
    }
    if op == 0xD7 && pp == 1 && rm.is_reg {
        // vpmovmskb r32, ymm/xmm
        var mask: u32 = 0
        for i in 0..nbytes {
            if (self.ymm[rm.rm][i] & 0x80) != 0 {
                mask |= u32(1) << Cast[u32](i)
            }
        }
        self.r[rm.reg] = u64(mask)
        return
    }
    self.halt = RxHalt.BadOp
}

// Writes MatchState into `cpu.state`.
RxCpu.StoreState(mut self, s: &MatchState) {
    self.WriteU64(AddrStateBase + Cast[u64](OffStateStackPtr), s.stack_ptr)
    self.WriteU64(AddrStateBase + Cast[u64](OffStateStackTop), s.stack_top)
    self.WriteU64(AddrStateBase + Cast[u64](OffStateStackCap), s.stack_cap)
    self.WriteU64(AddrStateBase + Cast[u64](OffStateValsPtr), s.vals_ptr)
    self.WriteU64(AddrStateBase + Cast[u64](OffStateValsLen), s.vals_len)
    self.WriteU64(AddrStateBase + Cast[u64](OffStatePollPtr), s.poll_ptr)
    self.WriteU64(AddrStateBase + Cast[u64](OffStateBudget), Trunc[u64](s.budget))
    self.WriteU64(AddrStateBase + Cast[u64](OffStateStartLoc), s.start_loc)
    self.WriteU64(AddrStateBase + Cast[u64](OffStateResumeLoc), s.resume_loc)
    self.WriteU64(AddrStateBase + Cast[u64](OffStateStarN), s.star_n)
    self.WriteU64(AddrStateBase + Cast[u64](OffStateScanAt), s.scan_at)
    self.WriteU32(AddrStateBase + Cast[u64](OffStateResumePc), s.resume_pc)
    self.WriteU32(AddrStateBase + Cast[u64](OffStateResume), s.resume)
    self.WriteU32(AddrStateBase + Cast[u64](OffStatePhase), s.phase)
    self.WriteU32(AddrStateBase + Cast[u64](OffStateStarLive), s.star_live)
    self.WriteU32(AddrStateBase + Cast[u64](OffStateSticky), s.sticky)
}

// Reads MatchState back from `cpu.state`.
RxCpu.LoadState(mut self): MatchState {
    return MatchState(
        stack_ptr: self.ReadU64(AddrStateBase + Cast[u64](OffStateStackPtr)),
        stack_top: self.ReadU64(AddrStateBase + Cast[u64](OffStateStackTop)),
        stack_cap: self.ReadU64(AddrStateBase + Cast[u64](OffStateStackCap)),
        vals_ptr: self.ReadU64(AddrStateBase + Cast[u64](OffStateValsPtr)),
        vals_len: self.ReadU64(AddrStateBase + Cast[u64](OffStateValsLen)),
        poll_ptr: self.ReadU64(AddrStateBase + Cast[u64](OffStatePollPtr)),
        budget: Trunc[i64](self.ReadU64(AddrStateBase + Cast[u64](OffStateBudget))),
        start_loc: self.ReadU64(AddrStateBase + Cast[u64](OffStateStartLoc)),
        resume_loc: self.ReadU64(AddrStateBase + Cast[u64](OffStateResumeLoc)),
        star_n: self.ReadU64(AddrStateBase + Cast[u64](OffStateStarN)),
        scan_at: self.ReadU64(AddrStateBase + Cast[u64](OffStateScanAt)),
        resume_pc: self.ReadU32(AddrStateBase + Cast[u64](OffStateResumePc)),
        resume: self.ReadU32(AddrStateBase + Cast[u64](OffStateResume)),
        phase: self.ReadU32(AddrStateBase + Cast[u64](OffStatePhase)),
        star_live: self.ReadU32(AddrStateBase + Cast[u64](OffStateStarLive)),
        sticky: self.ReadU32(AddrStateBase + Cast[u64](OffStateSticky)),
        pad: 0,
    )
}

error EmuCheckFailed

type RunEmuError = OutOfMemory | EmuCheckFailed

struct JitExecOutcome {
    matched: bool
    interrupted: bool
    step_limited: bool
    steps: u64
    polls: u64
    stack_grows: u64
    captures: []u32
}

// Executes `compiled` over `subject` from UTF-16 index `from_unit` in `RxCpu`, enforcing `step_limit`
// (`0` = off), optional `interrupt_after_polls`, and relocating the subject buffer across every yield.
RunCompiled(
    a: &Arena,
    compiled: &CompiledRegex,
    p: &regex.Program,
    subject: str,
    from_unit: u64,
    step_limit: u64,
    interrupt_after_polls: u64,
    initial_stack_cap: int,
): RunEmuError!JitExecOutcome from a, compiled, p {
    return try RunCompiledMode(a, compiled, p, subject, from_unit, step_limit, interrupt_after_polls, initial_stack_cap, false)
}

RunCompiledMode(
    a: &Arena,
    compiled: &CompiledRegex,
    p: &regex.Program,
    subject: str,
    from_unit: u64,
    step_limit: u64,
    interrupt_after_polls: u64,
    initial_stack_cap: int,
    resume_interrupts: bool,
): RunEmuError!JitExecOutcome from a, compiled, p {
    b := subject.AsBytes()
    unicode := p.flags.IsUnicode()
    from_pos := string.Advance(b, string.Pos(byte: 0, odd: false), from_unit)
    var eff_pos := from_pos
    var eff_unit := from_unit
    if unicode && eff_pos.odd && eff_unit > 0 {
        eff_pos = string.Pos(byte: eff_pos.byte, odd: false)
        eff_unit -= 1
    }
    start_loc := LocOfPos(eff_pos)

    var bt_cap := if initial_stack_cap > 0 { initial_stack_cap } else { 16 }
    var bt := try a.Slice[u8](bt_cap * SizeOfStackEntry)
    vals_cnt := Cast[int](p.slots + p.regs)
    var vals_buf := try a.Slice[u8](vals_cnt * SizeOfU64)
    for i in 0..vals_cnt {
        v := if i < Cast[int](p.slots) { regex.NoLoc } else { 0 }
        for k in 0..8 {
            vals_buf[i * 8 + k] = Trunc[u8](v >> Cast[u64](k * 8))
        }
    }
    var poll_buf := try a.Slice[u8](4)
    for k in 0..4 {
        poll_buf[k] = 0
    }

    var state := MatchState(
        stack_ptr: AddrBtBase,
        stack_top: 0,
        stack_cap: Cast[u64](bt_cap),
        vals_ptr: AddrValsBase,
        vals_len: Cast[u64](vals_cnt),
        poll_ptr: AddrPollBase,
        budget: Trunc[i64](regex.PollSteps),
        start_loc: start_loc,
        resume_loc: 0,
        star_n: 0,
        scan_at: 0,
        resume_pc: 0,
        resume: 0,
        phase: 0,
        star_live: 0,
        sticky: if p.flags.sticky { 1 } else { 0 },
        pad: 0,
    )

    var total_steps: u64 = 0
    var polls: u64 = 0
    var entries: u64 = 0
    var stack_grows: u64 = 0
    var matched := false
    var interrupted := false
    var step_limited := false

    for {
        slice_budget := regex.PollSteps
        state.budget = Trunc[i64](slice_budget)
        input_addr := if entries % 2 == 0 { AddrInputA } else { AddrInputB }
        entries += 1
        var cpu := try RxCpu.New(a, compiled.bytes, b, input_addr, mut bt[..], mut vals_buf[..], mut poll_buf[..])
        cpu.exec_len = compiled.code_len
        cpu.require_ibt = compiled.ibt
        cpu.StoreState(&state)

        // Seed volatile junk, callee-saved GPR sentinels, Win64 XMM6..XMM15 sentinels, and ABI arguments.
        cpu.r[0] = 0xDEAD_BEEF_0000_0000
        cpu.r[10] = 0xDEAD_BEEF_0000_0010
        cpu.r[11] = 0xDEAD_BEEF_0000_0011
        cpu.r[3] = 0x1111_2222_3333_4444
        cpu.r[5] = 0x5555_6666_7777_8888
        cpu.r[12] = 0xAAAA_0000_0000_0012
        cpu.r[13] = 0xAAAA_0000_0000_0013
        cpu.r[14] = 0xAAAA_0000_0000_0014
        cpu.r[15] = 0xAAAA_0000_0000_0015
        for xi in 0..16 {
            for bi in 0..16 {
                cpu.ymm[xi][bi] = Cast[u8]((xi * 19 + bi * 7 + 0x5A) & 0xFF)
            }
        }
        if compiled.abi == Abi.Win64 {
            cpu.r[6] = 0xAAAA_0000_0000_0006
            cpu.r[7] = 0xAAAA_0000_0000_0007
            cpu.r[1] = input_addr
            cpu.r[2] = Cast[u64](b.Len())
            cpu.r[8] = start_loc
            cpu.r[9] = AddrStateBase
        } else {
            cpu.r[8] = 0xDEAD_BEEF_0000_0008
            cpu.r[9] = 0xDEAD_BEEF_0000_0009
            cpu.r[7] = input_addr
            cpu.r[6] = Cast[u64](b.Len())
            cpu.r[2] = start_loc
            cpu.r[1] = AddrStateBase
        }

        cpu.Run(10_000_000)
        if cpu.halt != RxHalt.Ret {
            fail EmuCheckFailed
        }
        // Verify callee-saved GPRs, Win64 XMM6..XMM15, frame size, 16B stack alignment, and stack pointer restored.
        init_rsp := AddrStackBase + Cast[u64](NativeStackSize) - 8
        expected_drop := 16 + Cast[u64](compiled.frame_size)
        if cpu.r[4] != AddrStackBase + Cast[u64](NativeStackSize) ||
            cpu.max_rsp_drop != expected_drop ||
            ((init_rsp - cpu.max_rsp_drop) & 15) != 0 ||
            cpu.r[3] != 0x1111_2222_3333_4444 ||
            cpu.r[5] != 0x5555_6666_7777_8888 ||
            cpu.r[12] != 0xAAAA_0000_0000_0012 ||
            cpu.r[13] != 0xAAAA_0000_0000_0013 ||
            cpu.r[14] != 0xAAAA_0000_0000_0014 ||
            cpu.r[15] != 0xAAAA_0000_0000_0015 {
            fail EmuCheckFailed
        }
        if compiled.abi == Abi.Win64 {
            if cpu.r[6] != 0xAAAA_0000_0000_0006 || cpu.r[7] != 0xAAAA_0000_0000_0007 {
                fail EmuCheckFailed
            }
            for xi in 6..16 {
                for bi in 0..16 {
                    if cpu.ymm[xi][bi] != Cast[u8]((xi * 19 + bi * 7 + 0x5A) & 0xFF) {
                        fail EmuCheckFailed
                    }
                }
            }
        }
        // Verify frame descriptor at [rbp - 8] carries FrameKindRegex (5).
        if (cpu.desc_seen >> 28) != 5 {
            fail EmuCheckFailed
        }

        state = cpu.LoadState()
        spent := Trunc[i64](slice_budget) - state.budget
        if spent < 0 {
            fail EmuCheckFailed
        }
        total_steps += Cast[u64](spent)

        res := Trunc[u32](cpu.r[0])
        if step_limit != 0 && total_steps > step_limit {
            step_limited = true
            break
        }
        if res == u32(MatchResult.Match) {
            matched = true
            break
        }
        if res == u32(MatchResult.NoMatch) {
            matched = false
            break
        }
        if res == u32(MatchResult.StackFull) {
            stack_grows += 1
            new_cap := bt_cap * 2
            var grown := try a.Slice[u8](new_cap * SizeOfStackEntry)
            (mut grown[0..bt.Len()]).CopyFrom(bt[..])
            bt = grown
            bt_cap = new_cap
            state.stack_cap = Cast[u64](bt_cap)
            state.resume = 1
            continue
        }
        if res == u32(MatchResult.Interrupted) {
            if resume_interrupts {
                for k in 0..4 {
                    poll_buf[k] = 0
                }
                polls += 1
                state.resume = 1
                continue
            }
            interrupted = true
            break
        }
        if res != u32(MatchResult.Budget) {
            fail EmuCheckFailed
        }
        polls += 1
        if interrupt_after_polls != 0 && polls >= interrupt_after_polls {
            // Set TERM/interrupt word in `poll_buf` so the JIT sees `*poll_ptr != 0` on re-entry!
            poll_buf[0] = 1
        }
        state.resume = 1
    }

    var caps := try a.Slice[u32](if matched { Cast[int](p.slots) } else { 0 })
    if matched {
        var vals_u64 := try a.Slice[u64](Cast[int](p.slots))
        for i in 0..Cast[int](p.slots) {
            var u: u64 = 0
            for k in 0..8 {
                u |= u64(vals_buf[i * 8 + k]) << Cast[u64](k * 8)
            }
            vals_u64[i] = u
        }
        try ConvertCaptures(a, b, from_pos, from_unit, unicode, vals_u64[..], mut caps[..])
    }
    return JitExecOutcome(
        matched: matched,
        interrupted: interrupted,
        step_limited: step_limited,
        steps: total_steps,
        polls: polls,
        stack_grows: stack_grows,
        captures: caps[..],
    )
}
