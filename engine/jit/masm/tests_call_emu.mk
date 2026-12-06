// Why: Provides a memory-capable x86-64 test emulator (`CallMach`) for verifying call sequences, frame prologues, barriers, and slow paths without making code buffers executable.
// What: `CallMemBase`, `CallMemSize`, `CallStop`, `CallMach`, `CallOperand`, and execution/memory helpers (`CallMachNew`, `CallMach.Run`, `CallMach.Step`, `CallMach.Resume`).
// How: Wraps `Cpu` with a flat 64 KiB memory window, ModRM memory and RIP-relative decoding, `push`/`pop`/`call`/`btr` execution, and pause/resume hooks at `call` instructions.

// The memory window's base address and size: every address a test plants lies inside it.
const CallMemBase: u64 = 0x10_0000
const CallMemSize: int = 0x1_0000

// Why the machine stopped.
enum CallStop: u8 {
    // `Cpu` stopped: its own `halt` says why.
    Cpu
    // A `call` (FF /2): `target` is the address it would reach, `at` the offset after it.
    Call
    // The pc reached the stop offset.
    Stop
    // A memory operand outside the window, or a form outside the subset.
    Bad
}

// The machine: the registers and flags (`Cpu`), the memory window, why it stopped, and a stopped call's target.
struct CallMach {
    cpu: Cpu
    mem: List[u8]
    stop: CallStop
    target: u64
    at: int
}

// CallMachNew is a machine with zero registers and a zeroed window.
CallMachNew(a: &Arena): OutOfMemory!CallMach from a {
    var mem := List[u8].New(a)
    try mem.Resize(CallMemSize, 0)
    return CallMach(cpu: NewCpu(), mem: mem, stop: CallStop.Bad, target: 0, at: 0)
}

// CallMach.Ok is true when [addr, addr + n) lies in the window.
CallMach.Ok(&self, addr: u64, n: int): bool {
    return addr >= CallMemBase && addr - CallMemBase + Cast[u64](n) <= Cast[u64](CallMemSize)
}

// CallMach.Load reads n little-endian bytes at addr (the caller checked Ok).
CallMach.Load(&self, addr: u64, n: int): u64 {
    var v: u64 = 0
    at := Cast[int](addr - CallMemBase)
    for i in 0..n {
        v |= u64(self.mem.Items()[at + i]) << Cast[u64](i * 8)
    }
    return v
}

// CallMach.Store writes the low n bytes of v at addr (the caller checked Ok).
CallMach.Store(mut self, addr: u64, v: u64, n: int) {
    at := Cast[int](addr - CallMemBase)
    for i in 0..n {
        self.mem.ItemsMut()[at + i] = Trunc[u8](v >> Cast[u64](i * 8))
    }
}

// CallMach.Word and Put read and write the 8-byte word at addr, for the tests' setup and checks.
CallMach.Word(&self, addr: u64): u64 {
    return self.Load(addr, 8)
}

CallMach.Put(mut self, addr: u64, v: u64) {
    self.Store(addr, v, 8)
}

// CallMach.Run executes code from offset `from` until a call, the offset `stop_at`, a `Cpu` halt or 10,000 steps.
CallMach.Run(mut self, code: []u8, from: int, stop_at: int) {
    var pc := from
    for _ in 0..10_000 {
        if pc == stop_at {
            self.stop = CallStop.Stop
            self.at = pc
            return
        }
        if pc >= code.Len() {
            self.stop = CallStop.Cpu
            self.cpu.halt = Halt.End
            self.at = pc
            return
        }
        if !self.Step(code, mut pc) {
            self.at = pc
            return
        }
    }
    self.stop = CallStop.Bad
}

// The decoded memory operand of a ModRM form: its address and the pc after the ModRM bytes, or a register form.
struct CallOperand {
    is_mem: bool
    reg: int
    rm: int
    addr: u64
    pc: int
}

// CallMach.Operand decodes the ModRM at code[p] under rex; RIP-relative (mod 00, rm 101) addresses code offset
// `p + 5 + imm_len + disp`, the end of the instruction when `imm_len` immediate bytes follow the disp32.
CallMach.Operand(&self, code: []u8, p: int, rex: u8, imm_len: int): CallOperand {
    m := code[p]
    reg := Cast[int](((m >> 3) & 7) | ((rex & 4) << 1))
    if (m & 0xC7) == 0x05 {
        end := p + 5 + imm_len
        return CallOperand(is_mem: true, reg: reg, rm: -1, addr: Trunc[u64](i64(end) + i64(Le32(code, p + 1))), pc: p + 5)
    }
    d := self.cpu.ModRm(code, p, rex)
    return CallOperand(is_mem: !d.rm.is_reg, reg: reg, rm: d.rm.rm, addr: d.rm.addr, pc: d.pc)
}

// CallMach.Step executes one instruction at pc, advancing it; false when the machine stopped.
CallMach.Step(mut self, code: []u8, pc: mut int): bool {
    var p := *pc
    var rex: u8 = 0
    if code[p] >= 0x40 && code[p] <= 0x4F {
        rex = code[p]
        p += 1
    }
    w64 := (rex & 8) != 0
    op := code[p]
    if op >= 0x50 && op <= 0x5F {
        return self.PushPop(op, rex, pc, p + 1)
    }
    if op == 0x68 {
        self.Push(Trunc[u64](i64(Le32(code, p + 1))))
        *pc = p + 5
        return true
    }
    if op == 0x0F && (code[p + 1] == 0xB7 || code[p + 1] == 0xBA) {
        return self.Step0F(code, pc, p + 1, rex, w64)
    }
    if op == 0x85 || op == 0x89 || op == 0x8B || op == 0x8D || op == 0xC7 || op == 0xFF || op == 0x80 || op == 0x81 || op == 0x83 || (op < 0x40 && ((op & 7) == 1 || (op & 7) == 3)) {
        imm := if op == 0xC7 || op == 0x81 { 4 } else if op == 0x80 || op == 0x83 { 1 } else { 0 }
        o := self.Operand(code, p + 1, rex, imm)
        if o.is_mem || op == 0xFF {
            return self.MemOp(code, op, o, w64, pc)
        }
    }
    if !self.cpu.Step(code, pc) {
        self.stop = CallStop.Cpu
        return false
    }
    return true
}

// CallMach.Push and Pop move one word through rsp.
CallMach.Push(mut self, v: u64) {
    sp := self.cpu.r[4] -% 8
    self.cpu.r[4] = sp
    if self.Ok(sp, 8) {
        self.Store(sp, v, 8)
    }
}

// CallMach.PushPop executes push r (50+r) or pop r (58+r).
CallMach.PushPop(mut self, op: u8, rex: u8, pc: mut int, next: int): bool {
    r := Cast[int]((op & 7) | ((rex & 1) << 3))
    if op < 0x58 {
        self.Push(self.cpu.r[r])
    } else {
        sp := self.cpu.r[4]
        if !self.Ok(sp, 8) {
            self.stop = CallStop.Bad
            return false
        }
        v := self.Load(sp, 8)
        self.cpu.r[4] = sp +% 8
        self.cpu.r[r] = v
    }
    *pc = next
    return true
}

// CallMach.MemOp executes a one-byte opcode with a memory operand o, or FF on a register.
CallMach.MemOp(mut self, code: []u8, op: u8, o: CallOperand, w64: bool, pc: mut int): bool {
    n := if w64 { 8 } else { 4 }
    width := if op == 0x80 { 1 } else { n }
    digit := Trunc[u8](Cast[u32](o.reg) & 7)
    if op == 0x8D {
        self.cpu.Set(o.reg, o.addr, w64)
        *pc = o.pc
        return true
    }
    if op == 0xFF && digit == 2 {
        self.stop = CallStop.Call
        self.target = if !o.is_mem { self.cpu.r[o.rm] } else if self.Ok(o.addr, 8) { self.Load(o.addr, 8) } else { o.addr }
        *pc = o.pc
        return false
    }
    if o.is_mem && !self.Ok(o.addr, width) {
        self.stop = CallStop.Bad
        return false
    }
    cur := if o.is_mem { self.Load(o.addr, width) } else { self.cpu.r[o.rm] }
    var next := o.pc
    var res := cur
    var write := true
    if op == 0x85 {
        _ = self.cpu.Alu(4, cur, self.cpu.r[o.reg], w64)
        write = false
    } else if op == 0x89 {
        res = self.cpu.r[o.reg]
    } else if op == 0x8B {
        self.cpu.Set(o.reg, cur, w64)
        write = false
    } else if op == 0xC7 {
        res = Trunc[u64](i64(Le32(code, o.pc)))
        next = o.pc + 4
    } else if op == 0xFF {
        // inc (/0) and dec (/1) keep the carry flag.
        cf := self.cpu.cf
        res = self.cpu.Alu(if digit == 0 { 0 } else { 5 }, cur, 1, w64)
        self.cpu.cf = cf
    } else if op == 0x80 || op == 0x81 || op == 0x83 {
        imm := if op == 0x81 { i64(Le32(code, o.pc)) } else { i64(Trunc[i8](code[o.pc])) }
        next = o.pc + (if op == 0x81 { 4 } else { 1 })
        res = self.cpu.Alu(digit, cur, Trunc[u64](imm), w64 || op == 0x80)
        if op == 0x80 {
            // A byte compare: the flags of the 8-bit operation.
            self.cpu.zf = (cur & 0xFF) == (Trunc[u64](imm) & 0xFF)
            self.cpu.cf = (cur & 0xFF) < (Trunc[u64](imm) & 0xFF)
        }
        write = digit != 7
    } else if (op & 7) == 1 {
        res = self.cpu.Alu(op >> 3, cur, self.cpu.r[o.reg], w64)
        write = (op >> 3) != 7
    } else {
        // op r, m (row+3).
        v := self.cpu.Alu(op >> 3, self.cpu.r[o.reg], cur, w64)
        if (op >> 3) != 7 {
            self.cpu.Set(o.reg, v, w64)
        }
        write = false
    }
    if write {
        if o.is_mem {
            self.Store(o.addr, res, width)
        } else {
            self.cpu.Set(o.rm, res, w64)
        }
    }
    *pc = next
    return true
}

// CallMach.Step0F executes movzx r32, r/m16 (0F B7) and bt/btr r, imm8 (0F BA /4, /6).
CallMach.Step0F(mut self, code: []u8, pc: mut int, p: int, rex: u8, w64: bool): bool {
    imm := if code[p] == 0xBA { 1 } else { 0 }
    o := self.Operand(code, p + 1, rex, imm)
    if o.is_mem && !self.Ok(o.addr, 2) {
        self.stop = CallStop.Bad
        return false
    }
    if code[p] == 0xB7 {
        v := if o.is_mem { self.Load(o.addr, 2) } else { self.cpu.r[o.rm] & 0xFFFF }
        self.cpu.Set(o.reg, v, false)
        *pc = o.pc
        return true
    }
    if o.is_mem {
        self.stop = CallStop.Bad
        return false
    }
    bits: u64 = if w64 { 63 } else { 31 }
    bit := u64(code[o.pc]) & bits
    v := self.cpu.r[o.rm]
    self.cpu.cf = (v >> bit) & 1 == 1
    if (o.reg & 7) == 6 {
        self.cpu.Set(o.rm, v & (0xFFFF_FFFF_FFFF_FFFF ^ (u64(1) << bit)), w64)
    }
    *pc = o.pc + 1
    return true
}

// CallMach.Resume continues after a stopped call with rax = result, as the callee's `ret` would.
CallMach.Resume(mut self, code: []u8, result: u64, stop_at: int) {
    self.cpu.r[0] = result
    self.Run(code, self.at, stop_at)
}
