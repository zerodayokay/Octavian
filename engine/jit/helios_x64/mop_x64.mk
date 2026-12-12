// The x86-64 opcode table of Helios's machine form (engine docs 3.4, 5.13, 6.10, 6.11; (2)): every opcode a
// selector (HX13's O1 selection, HX19's lowering rules) puts in `helios_ir.MachInst.op` and the emitter (HX20)
// encodes, one row each. HX13 and HX19 add nothing: a missing form is a question for the coordinator.
//
// What the rows say, and who reads it. The allocators and the post-allocation rows never read this table: what they
// need is on the instruction itself (operand constraints, clobbers, `Inst*` flags; `helios_ir.MachFunc`). The table
// tells a selector how to lay out the operands (`MopShape`), what the immediate holds (`MopImm`), which CPU feature
// the form needs (`MopFeature`, for J9's check against the code object's feature set, 3.4), and how it treats the
// flags (6.11: BMI2's shifts leave them alone, so a selector may move one between a compare and its branch).
//
// Widths. Integer opcodes carry their width in the name (`Add32`, `Add64`): an `Int32` value takes the 32-bit form,
// a `Tagged`, `Word64`, `Index32` (zero-extended) or `Addr` value the 64-bit one.
//
// Addresses. A `DA`/`UA` row's address is its base operand and an optional index operand (the operand count says
// which), and its immediate is `MopDisp`'s packing: the signed displacement in the low 32 bits, the index scale's
// log2 in bits 32 and 33. A cage access `[r14 + idx*8 + disp]` (5.13) uses the `Cage` rows, whose base is the pinned
// `r14`; a `cx` field uses the `Cx` rows (`r15`). Spills and reloads are the allocation result's moves, never
// instructions.
//
// Macro opcodes (calls, barriers, inline allocation, exits, polls, post-call sequences, returns) are one instruction
// to the allocators, with their constraints, clobbers and flags set by the selector as the row says; HX20 expands
// each into the sequences of 3.8, 3.9, 5.9 and CT6.

/// A machine opcode: the tag is `helios_ir.MachInst.op`.
export enum MopX64: u16 {
    /// `mov r32, r32`: Copies the low 32 bits of a use, zero-extending (also Word64 to Int32 truncation).
    Mov32
    /// `mov r64, r64`: Copies a 64-bit use.
    Mov64
    /// `mov r32, imm32`: Loads imm's low 32 bits, zero-extended.
    Mov32I
    /// `mov r64, imm64`: Loads imm (the encoder picks the shortest `mov` form, never `xor`, which would write the flags).
    Mov64I
    /// `movzx r32, r8`: Zero-extends a use's low byte.
    Movzx8
    /// `movzx r32, r16`: Zero-extends a use's low 16 bits.
    Movzx16
    /// `movsx r32, r8`: Sign-extends a use's low byte.
    Movsx8
    /// `movsx r32, r16`: Sign-extends a use's low 16 bits.
    Movsx16
    /// `movsxd r64, r32`: Sign-extends an int32 to 64 bits.
    Movsxd
    /// `movzx r32, m8`: Loads 8 bits at the address, zero-extended to 32.
    Load8Zx
    /// `movsx r32, m8`: Loads 8 bits at the address, sign-extended to 32.
    Load8Sx
    /// `movzx r32, m16`: Loads 16 bits at the address, zero-extended to 32.
    Load16Zx
    /// `movsx r32, m16`: Loads 16 bits at the address, sign-extended to 32.
    Load16Sx
    /// `mov r32, m32`: Loads 32 bits at the address, zero-extended.
    Load32
    /// `movsxd r64, m32`: Loads 32 bits at the address, sign-extended to 64.
    Load32Sx
    /// `mov r64, m64`: Loads 64 bits at the address.
    Load64
    /// `mov m8, r8`: Stores a use's low 8 bits at the address.
    Store8
    /// `mov m16, r16`: Stores a use's low 16 bits at the address.
    Store16
    /// `mov m32, r32`: Stores a use's low 32 bits at the address.
    Store32
    /// `mov m64, r64`: Stores a use's low 64 bits at the address.
    Store64
    /// `lea r32, m`: The address's low 32 bits (int32 address arithmetic, 5.13).
    Lea32
    /// `lea r64, m`: The address (5.13's address arithmetic).
    Lea64
    /// `mov r32, [r14 + idx*8 + disp]`: Loads 32 bits of a cage field: one `[r14 + idx*8 + imm]` operand (5.13).
    LoadCage32
    /// `mov r64, [r14 + idx*8 + disp]`: Loads a cage field's 64 bits.
    LoadCage64
    /// `mov [r14 + idx*8 + disp], r32`: Stores 32 bits to a cage field (operands: value, index); a reference store takes `Barrier` too (CT6).
    StoreCage32
    /// `mov [r14 + idx*8 + disp], r64`: Stores 64 bits to a cage field (operands: value, index).
    StoreCage64
    /// `lea r64, [r14 + idx*8]`: The address of a cage index (an `Addr` value, J26).
    DecodeCage
    /// `mov r64, [r15 + disp]`: Loads the `cx` field at offset imm.
    LoadCx64
    /// `mov r32, [r15 + disp]`: Loads 32 bits of the `cx` field at offset imm.
    LoadCx32
    /// `mov [r15 + disp], r64`: Stores to the `cx` field at offset imm.
    StoreCx64
    /// `add r32, r32`: Def = use 0 add use 1, 32-bit; the def reuses use 0's register.
    Add32
    /// `add r64, r64`: Def = use 0 add use 1, 64-bit; the def reuses use 0's register.
    Add64
    /// `sub r32, r32`: Def = use 0 sub use 1, 32-bit; the def reuses use 0's register.
    Sub32
    /// `sub r64, r64`: Def = use 0 sub use 1, 64-bit; the def reuses use 0's register.
    Sub64
    /// `and r32, r32`: Def = use 0 and use 1, 32-bit; the def reuses use 0's register.
    And32
    /// `and r64, r64`: Def = use 0 and use 1, 64-bit; the def reuses use 0's register.
    And64
    /// `or r32, r32`: Def = use 0 or use 1, 32-bit; the def reuses use 0's register.
    Or32
    /// `or r64, r64`: Def = use 0 or use 1, 64-bit; the def reuses use 0's register.
    Or64
    /// `xor r32, r32`: Def = use 0 xor use 1, 32-bit; the def reuses use 0's register.
    Xor32
    /// `xor r64, r64`: Def = use 0 xor use 1, 64-bit; the def reuses use 0's register.
    Xor64
    /// `imul r32, r32`: Def = use 0 imul use 1, 32-bit; the def reuses use 0's register.
    Imul32
    /// `imul r64, r64`: Def = use 0 imul use 1, 64-bit; the def reuses use 0's register.
    Imul64
    /// `add r32, imm32`: Def = use add imm (sign-extended imm32), 32-bit; the def reuses the use's register.
    Add32I
    /// `add r64, imm32`: Def = use add imm (sign-extended imm32), 64-bit; the def reuses the use's register.
    Add64I
    /// `sub r32, imm32`: Def = use sub imm (sign-extended imm32), 32-bit; the def reuses the use's register.
    Sub32I
    /// `sub r64, imm32`: Def = use sub imm (sign-extended imm32), 64-bit; the def reuses the use's register.
    Sub64I
    /// `and r32, imm32`: Def = use and imm (sign-extended imm32), 32-bit; the def reuses the use's register.
    And32I
    /// `and r64, imm32`: Def = use and imm (sign-extended imm32), 64-bit; the def reuses the use's register.
    And64I
    /// `or r32, imm32`: Def = use or imm (sign-extended imm32), 32-bit; the def reuses the use's register.
    Or32I
    /// `or r64, imm32`: Def = use or imm (sign-extended imm32), 64-bit; the def reuses the use's register.
    Or64I
    /// `xor r32, imm32`: Def = use xor imm (sign-extended imm32), 32-bit; the def reuses the use's register.
    Xor32I
    /// `xor r64, imm32`: Def = use xor imm (sign-extended imm32), 64-bit; the def reuses the use's register.
    Xor64I
    /// `imul r32, r32, imm32`: Def = use * imm, 32-bit (three-operand form: no reuse).
    Imul32I
    /// `imul r64, r64, imm32`: Def = use * imm, 64-bit.
    Imul64I
    /// `mul r64`: rdx:rax = rax * use, unsigned (magic-number division, 6.11): fixed operands use rax, use src, def rdx, def rax.
    Mul64Wide
    /// `imul r64`: rdx:rax = rax * use, signed: fixed operands as `Mul64Wide`.
    Imul64Wide
    /// `cdq`: edx = the sign of eax: fixed operands use rax, def rdx.
    Cdq
    /// `cqo`: rdx = the sign of rax: fixed operands use rax, def rdx.
    Cqo
    /// `idiv r32`: Signed 32-bit divide of rdx:rax by a use: fixed operands use rax, use rdx, use divisor, def rax (quotient), def rdx (remainder) (5.12's idiv constraint).
    Idiv32
    /// `div r32`: Unsigned 32-bit divide: fixed operands as `Idiv32`.
    Div32
    /// `idiv r64`: Signed 64-bit divide of rdx:rax by a use: fixed operands use rax, use rdx, use divisor, def rax (quotient), def rdx (remainder) (5.12's idiv constraint).
    Idiv64
    /// `div r64`: Unsigned 64-bit divide: fixed operands as `Idiv64`.
    Div64
    /// `neg r32`: Def = neg use, 32-bit; the def reuses the use's register.
    Neg32
    /// `neg r64`: Def = neg use, 64-bit; the def reuses the use's register.
    Neg64
    /// `not r32`: Def = not use, 32-bit; the def reuses the use's register.
    Not32
    /// `not r64`: Def = not use, 64-bit; the def reuses the use's register.
    Not64
    /// `shl r32, cl`: Def = use 0 shl by cl, 32-bit: operands def (reusing operand 1), use value, use count fixed in rcx (5.12's shift constraint).
    Shl32
    /// `shl r32, imm8`: Def = use shl by imm & 31, 32-bit; the def reuses the use's register.
    Shl32I
    /// `shl r64, cl`: Def = use 0 shl by cl, 64-bit: operands def (reusing operand 1), use value, use count fixed in rcx (5.12's shift constraint).
    Shl64
    /// `shl r64, imm8`: Def = use shl by imm & 63, 64-bit; the def reuses the use's register.
    Shl64I
    /// `shr r32, cl`: Def = use 0 shr by cl, 32-bit: operands def (reusing operand 1), use value, use count fixed in rcx (5.12's shift constraint).
    Shr32
    /// `shr r32, imm8`: Def = use shr by imm & 31, 32-bit; the def reuses the use's register.
    Shr32I
    /// `shr r64, cl`: Def = use 0 shr by cl, 64-bit: operands def (reusing operand 1), use value, use count fixed in rcx (5.12's shift constraint).
    Shr64
    /// `shr r64, imm8`: Def = use shr by imm & 63, 64-bit; the def reuses the use's register.
    Shr64I
    /// `sar r32, cl`: Def = use 0 sar by cl, 32-bit: operands def (reusing operand 1), use value, use count fixed in rcx (5.12's shift constraint).
    Sar32
    /// `sar r32, imm8`: Def = use sar by imm & 31, 32-bit; the def reuses the use's register.
    Sar32I
    /// `sar r64, cl`: Def = use 0 sar by cl, 64-bit: operands def (reusing operand 1), use value, use count fixed in rcx (5.12's shift constraint).
    Sar64
    /// `sar r64, imm8`: Def = use sar by imm & 63, 64-bit; the def reuses the use's register.
    Sar64I
    /// `rol r32, cl`: Def = use 0 rol by cl, 32-bit: operands def (reusing operand 1), use value, use count fixed in rcx (5.12's shift constraint).
    Rol32
    /// `rol r32, imm8`: Def = use rol by imm & 31, 32-bit; the def reuses the use's register.
    Rol32I
    /// `rol r64, cl`: Def = use 0 rol by cl, 64-bit: operands def (reusing operand 1), use value, use count fixed in rcx (5.12's shift constraint).
    Rol64
    /// `rol r64, imm8`: Def = use rol by imm & 63, 64-bit; the def reuses the use's register.
    Rol64I
    /// `ror r32, cl`: Def = use 0 ror by cl, 32-bit: operands def (reusing operand 1), use value, use count fixed in rcx (5.12's shift constraint).
    Ror32
    /// `ror r32, imm8`: Def = use ror by imm & 31, 32-bit; the def reuses the use's register.
    Ror32I
    /// `ror r64, cl`: Def = use 0 ror by cl, 64-bit: operands def (reusing operand 1), use value, use count fixed in rcx (5.12's shift constraint).
    Ror64
    /// `ror r64, imm8`: Def = use ror by imm & 63, 64-bit; the def reuses the use's register.
    Ror64I
    /// `shlx r32, r32, r32`: Def = use 0 shl by use 1, 32-bit, three-operand, flags untouched (BMI2, 6.11).
    Shlx32
    /// `shlx r64, r64, r64`: Def = use 0 shl by use 1, 64-bit, three-operand, flags untouched (BMI2, 6.11).
    Shlx64
    /// `shrx r32, r32, r32`: Def = use 0 shr by use 1, 32-bit, three-operand, flags untouched (BMI2, 6.11).
    Shrx32
    /// `shrx r64, r64, r64`: Def = use 0 shr by use 1, 64-bit, three-operand, flags untouched (BMI2, 6.11).
    Shrx64
    /// `sarx r32, r32, r32`: Def = use 0 sar by use 1, 32-bit, three-operand, flags untouched (BMI2, 6.11).
    Sarx32
    /// `sarx r64, r64, r64`: Def = use 0 sar by use 1, 64-bit, three-operand, flags untouched (BMI2, 6.11).
    Sarx64
    /// `andn r32, r32, r32`: Def = (not use 0) and use 1, 32-bit (BMI1).
    Andn32
    /// `tzcnt r32, r32`: Def = the trailing zero count of the use (32 for 0).
    Tzcnt32
    /// `lzcnt r32, r32`: Def = the leading zero count of the use (32 for 0; `Math.clz32`).
    Lzcnt32
    /// `popcnt r32, r32`: Def = the set-bit count of the use.
    Popcnt32
    /// `bsf r32, r32`: Def = the lowest set bit's index (undefined for 0; ZF set).
    Bsf32
    /// `bsr r32, r32`: Def = the highest set bit's index (undefined for 0; ZF set).
    Bsr32
    /// `bswap r32`: Def = the use byte-reversed; the def reuses the use's register.
    Bswap32
    /// `bt r32, r32`: CF = bit use 1 of use 0.
    Bt32
    /// `andn r64, r64, r64`: Def = (not use 0) and use 1, 64-bit (BMI1).
    Andn64
    /// `tzcnt r64, r64`: Def = the trailing zero count of the use (64 for 0).
    Tzcnt64
    /// `lzcnt r64, r64`: Def = the leading zero count of the use (64 for 0).
    Lzcnt64
    /// `popcnt r64, r64`: Def = the set-bit count of the use.
    Popcnt64
    /// `bsf r64, r64`: Def = the lowest set bit's index (undefined for 0; ZF set).
    Bsf64
    /// `bsr r64, r64`: Def = the highest set bit's index (undefined for 0; ZF set).
    Bsr64
    /// `bswap r64`: Def = the use byte-reversed; the def reuses the use's register.
    Bswap64
    /// `bt r64, r64`: CF = bit use 1 of use 0.
    Bt64
    /// `cmp r32, r32`: Flags of use 0 - use 1, 32-bit (5.13: a compare feeding a branch fuses into cmp/jcc).
    Cmp32
    /// `cmp r32, imm32`: Flags of use - imm, 32-bit.
    Cmp32I
    /// `test r32, r32`: Flags of use 0 and use 1, 32-bit.
    Test32
    /// `test r32, imm32`: Flags of use and imm, 32-bit.
    Test32I
    /// `cmovcc r32, r32`: Def = use 1 when condition imm holds, else use 0, 32-bit; the def reuses use 0.
    Cmov32
    /// `cmp r64, r64`: Flags of use 0 - use 1, 64-bit (5.13: a compare feeding a branch fuses into cmp/jcc).
    Cmp64
    /// `cmp r64, imm32`: Flags of use - imm, 64-bit.
    Cmp64I
    /// `test r64, r64`: Flags of use 0 and use 1, 64-bit.
    Test64
    /// `test r64, imm32`: Flags of use and imm, 64-bit.
    Test64I
    /// `cmovcc r64, r64`: Def = use 1 when condition imm holds, else use 0, 64-bit; the def reuses use 0.
    Cmov64
    /// `cmp r32, m32`: Flags of use 0 - the 32 bits at the address (a single-use load folded, 6.11): operands use, base[, index].
    Cmp32M
    /// `cmp r64, m64`: Flags of use 0 - the 64 bits at the address: operands use, base[, index].
    Cmp64M
    /// `setcc r8; movzx r32, r8`: Def = 1 when condition imm holds, else 0 (an Int32 or Bit), zero-extended.
    Setcc
    /// `xchg m32, r32`: Swaps a use with the 32 bits at the address, atomically: operands def (old value, reusing operand 1), use value, base[, index].
    Xchg32
    /// `lock xadd m32, r32`: Adds a use to the 32 bits at the address atomically and defines the old value: operands def (reusing operand 1), use value, base[, index].
    LockXadd32
    /// `lock cmpxchg m32, r32`: Compare-and-swap of the 32 bits at the address: operands def rax (old value), use rax (expected), use new value, base[, index].
    LockCmpxchg32
    /// `xchg m64, r64`: Swaps a use with the 64 bits at the address, atomically: operands def (old value, reusing operand 1), use value, base[, index].
    Xchg64
    /// `lock xadd m64, r64`: Adds a use to the 64 bits at the address atomically and defines the old value: operands def (reusing operand 1), use value, base[, index].
    LockXadd64
    /// `lock cmpxchg m64, r64`: Compare-and-swap of the 64 bits at the address: operands def rax (old value), use rax (expected), use new value, base[, index].
    LockCmpxchg64
    /// `mfence`: A full fence.
    Mfence
    /// `lfence`: A load fence (speculation barrier).
    Lfence
    /// `pause`: A spin-wait hint.
    Pause
    /// `jmp rel32`: Goes to the block's only successor.
    Jmp
    /// `jcc rel32`: Goes to successor 0 when condition imm holds, else to successor 1.
    Jcc
    /// `jmp [table + idx*8]`: Goes to successor `use` when it is below the case count, else to the last successor (a dense `Switch`): the emitter writes the bounds check and the table.
    JmpTable
    /// `ret`: Returns from the frame; uses the result fixed in rax (the epilogue is `Return`'s).
    Ret
    /// `int3`: A breakpoint.
    Int3
    /// `ud2`: An unreachable trap.
    Ud2
    /// `movsd xmm, xmm`: Copies a double between XMM registers (movaps in the encoder).
    Movsd
    /// `movsd xmm, m64`: Loads a double at the address.
    MovsdLoad
    /// `movsd m64, xmm`: Stores a double at the address (NaN canonicalized before, J6).
    MovsdStore
    /// `movss xmm, m32`: Loads a float at the address (`Float32Array`; `Cvtss2sd` follows).
    MovssLoad
    /// `movss m32, xmm`: Stores a float at the address.
    MovssStore
    /// `movq xmm, r64`: Moves a general register's 64 bits into an XMM register (a double's bits).
    MovqToXmm
    /// `movq r64, xmm`: Moves an XMM register's low 64 bits into a general register.
    MovqFromXmm
    /// `movd xmm, r32`: Moves a general register's low 32 bits into an XMM register's low lane.
    MovdToXmm
    /// `movd r32, xmm`: Moves an XMM register's low lane into a general register.
    MovdFromXmm
    /// `addsd xmm, xmm`: Def = use 0 add use 1, IEEE double; the def reuses use 0.
    Addsd
    /// `subsd xmm, xmm`: Def = use 0 sub use 1, IEEE double; the def reuses use 0.
    Subsd
    /// `mulsd xmm, xmm`: Def = use 0 mul use 1, IEEE double; the def reuses use 0.
    Mulsd
    /// `divsd xmm, xmm`: Def = use 0 div use 1, IEEE double; the def reuses use 0.
    Divsd
    /// `minsd xmm, xmm`: Def = use 0 min use 1, IEEE double; the def reuses use 0 (min/max are not JavaScript's Math.min/max on NaN and -0, 6.10).
    Minsd
    /// `maxsd xmm, xmm`: Def = use 0 max use 1, IEEE double; the def reuses use 0 (min/max are not JavaScript's Math.min/max on NaN and -0, 6.10).
    Maxsd
    /// `sqrtsd xmm, xmm`: Def = the square root of the use.
    Sqrtsd
    /// `ucomisd xmm, xmm`: Flags of comparing two doubles (PF set when unordered).
    Ucomisd
    /// `cvtsi2sd xmm, r32`: Def = an int32 as a double (exact).
    Cvtsi2sd32
    /// `cvtsi2sd xmm, r64`: Def = an int64 as a double (a uint32 zero-extended first, exact).
    Cvtsi2sd64
    /// `cvttsd2si r32, xmm`: Def = a double truncated to int32; 0x80000000 when out of range (5.5's slow path).
    Cvttsd2si32
    /// `cvttsd2si r64, xmm`: Def = a double truncated to int64; 0x8000000000000000 when out of range.
    Cvttsd2si64
    /// `cvtsd2ss xmm, xmm`: Def = a double rounded to a float (`Math.fround`, `Float32Array` stores).
    Cvtsd2ss
    /// `cvtss2sd xmm, xmm`: Def = a float as a double (exact).
    Cvtss2sd
    /// `andpd xmm, xmm`: Def = use 0 and use 1, bitwise over 128 bits (abs, neg, zeroing); the def reuses use 0.
    Andpd
    /// `andnpd xmm, xmm`: Def = use 0 andn use 1, bitwise over 128 bits (abs, neg, zeroing); the def reuses use 0.
    Andnpd
    /// `orpd xmm, xmm`: Def = use 0 or use 1, bitwise over 128 bits (abs, neg, zeroing); the def reuses use 0.
    Orpd
    /// `xorpd xmm, xmm`: Def = use 0 xor use 1, bitwise over 128 bits (abs, neg, zeroing); the def reuses use 0.
    Xorpd
    /// `roundsd xmm, xmm, imm8`: Def = the use rounded by mode imm (floor 9, ceil 10, trunc 11; 13 BI6, L4-19).
    Roundsd
    /// `movdqu xmm, m128`: Loads 128 bits at the address.
    MovdquLoad
    /// `movdqu m128, xmm`: Stores 128 bits at the address.
    MovdquStore
    /// `movdqa xmm, xmm`: Copies 128 bits between XMM registers.
    Movdqa
    /// `paddd xmm, xmm`: Def = lane-wise `paddd` of use 0 and use 1; the def reuses use 0.
    Paddd
    /// `psubd xmm, xmm`: Def = lane-wise `psubd` of use 0 and use 1; the def reuses use 0.
    Psubd
    /// `pmulld xmm, xmm`: Def = lane-wise `pmulld` of use 0 and use 1; the def reuses use 0.
    Pmulld
    /// `pand xmm, xmm`: Def = lane-wise `pand` of use 0 and use 1; the def reuses use 0.
    Pand
    /// `pandn xmm, xmm`: Def = lane-wise `pandn` of use 0 and use 1; the def reuses use 0.
    Pandn
    /// `por xmm, xmm`: Def = lane-wise `por` of use 0 and use 1; the def reuses use 0.
    Por
    /// `pxor xmm, xmm`: Def = lane-wise `pxor` of use 0 and use 1; the def reuses use 0.
    Pxor
    /// `pslld xmm, xmm`: Def = lane-wise `pslld` of use 0 and use 1 (shifts: by use 1's low 64 bits); the def reuses use 0.
    Pslld
    /// `psrad xmm, xmm`: Def = lane-wise `psrad` of use 0 and use 1 (shifts: by use 1's low 64 bits); the def reuses use 0.
    Psrad
    /// `psrld xmm, xmm`: Def = lane-wise `psrld` of use 0 and use 1 (shifts: by use 1's low 64 bits); the def reuses use 0.
    Psrld
    /// `pcmpeqd xmm, xmm`: Def = lane-wise `pcmpeqd` of use 0 and use 1; the def reuses use 0.
    Pcmpeqd
    /// `pcmpgtd xmm, xmm`: Def = lane-wise `pcmpgtd` of use 0 and use 1; the def reuses use 0.
    Pcmpgtd
    /// `pminsd xmm, xmm`: Def = lane-wise `pminsd` of use 0 and use 1; the def reuses use 0.
    Pminsd
    /// `pmaxsd xmm, xmm`: Def = lane-wise `pmaxsd` of use 0 and use 1; the def reuses use 0.
    Pmaxsd
    /// `packusdw xmm, xmm`: Def = lane-wise `packusdw` of use 0 and use 1; the def reuses use 0.
    Packusdw
    /// `packuswb xmm, xmm`: Def = lane-wise `packuswb` of use 0 and use 1; the def reuses use 0.
    Packuswb
    /// `packssdw xmm, xmm`: Def = lane-wise `packssdw` of use 0 and use 1; the def reuses use 0.
    Packssdw
    /// `addpd xmm, xmm`: Def = lane-wise `addpd` of use 0 and use 1; the def reuses use 0.
    Addpd
    /// `subpd xmm, xmm`: Def = lane-wise `subpd` of use 0 and use 1; the def reuses use 0.
    Subpd
    /// `mulpd xmm, xmm`: Def = lane-wise `mulpd` of use 0 and use 1; the def reuses use 0.
    Mulpd
    /// `divpd xmm, xmm`: Def = lane-wise `divpd` of use 0 and use 1; the def reuses use 0.
    Divpd
    /// `addps xmm, xmm`: Def = lane-wise `addps` of use 0 and use 1; the def reuses use 0.
    Addps
    /// `subps xmm, xmm`: Def = lane-wise `subps` of use 0 and use 1; the def reuses use 0.
    Subps
    /// `mulps xmm, xmm`: Def = lane-wise `mulps` of use 0 and use 1; the def reuses use 0.
    Mulps
    /// `divps xmm, xmm`: Def = lane-wise `divps` of use 0 and use 1; the def reuses use 0.
    Divps
    /// `pslld xmm, imm8`: Def = lane-wise `pslld` of the use by imm; the def reuses the use.
    PslldI
    /// `psrad xmm, imm8`: Def = lane-wise `psrad` of the use by imm; the def reuses the use.
    PsradI
    /// `psrld xmm, imm8`: Def = lane-wise `psrld` of the use by imm; the def reuses the use.
    PsrldI
    /// `sqrtpd xmm, xmm`: Def = lane-wise `sqrtpd` of the use.
    Sqrtpd
    /// `sqrtps xmm, xmm`: Def = lane-wise `sqrtps` of the use.
    Sqrtps
    /// `cvtdq2pd xmm, xmm`: Def = lane-wise `cvtdq2pd` of the use.
    Cvtdq2pd
    /// `cvttpd2dq xmm, xmm`: Def = lane-wise `cvttpd2dq` of the use.
    Cvttpd2dq
    /// `cvtps2pd xmm, xmm`: Def = lane-wise `cvtps2pd` of the use.
    Cvtps2pd
    /// `cvtpd2ps xmm, xmm`: Def = lane-wise `cvtpd2ps` of the use.
    Cvtpd2ps
    /// `cvtdq2ps xmm, xmm`: Def = lane-wise `cvtdq2ps` of the use.
    Cvtdq2ps
    /// `cvttps2dq xmm, xmm`: Def = lane-wise `cvttps2dq` of the use.
    Cvttps2dq
    /// `pshufd xmm, xmm, imm8`: Def = the use's dword lanes shuffled by imm (a splat is imm 0).
    Pshufd
    /// `pblendvb xmm, xmm, xmm0`: Def = bytes of use 1 where mask use 2 (fixed xmm0) is set, else of use 0: operands def (reusing operand 1), use, use, use mask in xmm0.
    Pblendvb
    /// `vmovdqu ymm, m256`: Loads 256 bits at the address.
    VMovdquLoad
    /// `vmovdqu m256, ymm`: Stores 256 bits at the address.
    VMovdquStore
    /// `vmovdqa ymm, ymm`: Copies 256 bits between YMM registers.
    VMovdqa
    /// `vpaddd ymm, ymm, ymm`: Def = lane-wise `paddd` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VPaddd
    /// `vpsubd ymm, ymm, ymm`: Def = lane-wise `psubd` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VPsubd
    /// `vpmulld ymm, ymm, ymm`: Def = lane-wise `pmulld` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VPmulld
    /// `vpand ymm, ymm, ymm`: Def = lane-wise `pand` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VPand
    /// `vpandn ymm, ymm, ymm`: Def = lane-wise `pandn` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VPandn
    /// `vpor ymm, ymm, ymm`: Def = lane-wise `por` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VPor
    /// `vpxor ymm, ymm, ymm`: Def = lane-wise `pxor` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VPxor
    /// `vpslld ymm, ymm, ymm`: Def = lane-wise `pslld` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VPslld
    /// `vpsrad ymm, ymm, ymm`: Def = lane-wise `psrad` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VPsrad
    /// `vpsrld ymm, ymm, ymm`: Def = lane-wise `psrld` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VPsrld
    /// `vpcmpeqd ymm, ymm, ymm`: Def = lane-wise `pcmpeqd` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VPcmpeqd
    /// `vpcmpgtd ymm, ymm, ymm`: Def = lane-wise `pcmpgtd` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VPcmpgtd
    /// `vpminsd ymm, ymm, ymm`: Def = lane-wise `pminsd` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VPminsd
    /// `vpmaxsd ymm, ymm, ymm`: Def = lane-wise `pmaxsd` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VPmaxsd
    /// `vpackusdw ymm, ymm, ymm`: Def = lane-wise `packusdw` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VPackusdw
    /// `vpackuswb ymm, ymm, ymm`: Def = lane-wise `packuswb` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VPackuswb
    /// `vaddpd ymm, ymm, ymm`: Def = lane-wise `addpd` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VAddpd
    /// `vsubpd ymm, ymm, ymm`: Def = lane-wise `subpd` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VSubpd
    /// `vmulpd ymm, ymm, ymm`: Def = lane-wise `mulpd` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VMulpd
    /// `vdivpd ymm, ymm, ymm`: Def = lane-wise `divpd` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VDivpd
    /// `vaddps ymm, ymm, ymm`: Def = lane-wise `addps` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VAddps
    /// `vsubps ymm, ymm, ymm`: Def = lane-wise `subps` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VSubps
    /// `vmulps ymm, ymm, ymm`: Def = lane-wise `mulps` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VMulps
    /// `vdivps ymm, ymm, ymm`: Def = lane-wise `divps` of use 0 and use 1 over 256 bits, three-operand (no reuse).
    VDivps
    /// `vsqrtpd ymm, ymm`: Def = lane-wise `sqrtpd` of the use over 256 bits.
    VSqrtpd
    /// `vsqrtps ymm, ymm`: Def = lane-wise `sqrtps` of the use over 256 bits.
    VSqrtps
    /// `vcvtdq2pd ymm, ymm`: Def = lane-wise `cvtdq2pd` of the use over 256 bits.
    VCvtdq2pd
    /// `vcvttpd2dq ymm, ymm`: Def = lane-wise `cvttpd2dq` of the use over 256 bits.
    VCvttpd2dq
    /// `vcvtps2pd ymm, ymm`: Def = lane-wise `cvtps2pd` of the use over 256 bits.
    VCvtps2pd
    /// `vcvtpd2ps ymm, ymm`: Def = lane-wise `cvtpd2ps` of the use over 256 bits.
    VCvtpd2ps
    /// `vpbroadcastd ymm, xmm`: Def = the use's low dword in every lane.
    VPbroadcastd
    /// `vbroadcastsd ymm, xmm`: Def = the use's low double in every lane.
    VBroadcastsd
    /// `vextracti128 xmm, ymm, imm8`: Def = the use's 128-bit half imm (reductions).
    VExtracti128
    /// `vpblendvb ymm, ymm, ymm, ymm`: Def = bytes of use 1 where mask use 2 is set, else of use 0: operands def, use, use, use mask.
    VPblendvb
    /// `vzeroupper`: Clears every YMM upper half: before any call or return after 256-bit code (6.10).
    Vzeroupper
    /// `call (default form)`: A JS call by the default form (3.8): operands use callee, use this, the argument uses (written to Lumen cells by the sequence), def result fixed in rax; flags InstCallJs, InstSafepoint, InstLazyExit; clobbers `JsCallClobbers`.
    CallJs
    /// `call rel32 (fast entry)`: A native fast-path call (5.6): uses fixed in r10, rdi, rsi, rdx, rcx, r8, r9 and stack-constrained further arguments, def result in rax; imm the callee code object; flags as `CallJs`.
    CallFast
    /// `call [rip+ShimSlot]`: A C-ABI shim call (3.8): uses fixed in the ABI's argument registers (`ShimArgGpr`), def result in rax; imm the shim; flags InstCallShim, and InstSafepoint when it may collect; clobbers `ShimCallClobbers`.
    CallShim
    /// `call stub`: An IC stub call (5.7): its operands fixed by the stub record's convention (r13 the stub's r0, so clobbered); imm the stub record.
    CallStub
    /// `write barrier (CT6)`: The write barrier after a reference store: uses object and stored value; the slow path is a non-collecting call (3.8's barrier row) with its clobbers.
    Barrier
    /// `inline allocation (5.13)`: An inline nursery allocation: def the new object's cage index; imm the size and shape; its slow path is a collecting shim: InstSafepoint, with a stack map.
    AllocInline
    /// `check shape (5.9, A-22)`: Guard receiver object (use 0, `Index32`) has one of `ExtraRun(imm)` shape ids; on miss exits with `A-22` owner compare in its exit stub.
    CheckShape
    /// `jcc exit snippet`: A guard: when condition imm holds, `mov eax, descriptor; jmp exit_stub` (5.9); flag InstExit; uses nothing but the frame state's values (the exit's recipes).
    ExitIf
    /// `jmp exit snippet`: An unconditional exit (`Exit` terminator; imm its kind); flags InstExit, InstTerminator.
    Exit
    /// `back-edge poll (CT11.2)`: The back-edge test of `cx.interrupt`, whose slow path calls the interrupt stub at the loop header's exit descriptor: InstExit (and InstSafepoint when the stub may collect).
    Poll
    /// `post-call sequence (CT9.2)`: After a may-throw or deps-relying call: the sentinel `jae` and the dependency-byte test, whose failure is the call's lazy exit (CT4.7): uses the call's result.
    PostCall
    /// `dependency-byte test (CT12.3, J44)`: An entry's dependency-byte test (3.9): its slow path validates (J38) or detours; InstExit for OSR and resume entries.
    DepTest
    /// `epilogue and ret`: Returns the use fixed in rax through the epilogue of 3.9 (restoring `cx.lumen_fp` first, 3.8).
    Return
    /// `sentinel return`: Returns the EXC (imm 0) or TERM (imm 1) sentinel (CT9.1, CT11.3).
    ReturnSentinel
    /// `jump table`: A `Switch` terminator: uses the key; imm names the case run; the emitter picks compares or a table.
    Switch
    /// `int div/mod`: Safe Int32 division/remainder or div/mod/mul-minus-zero predicate (imm: IR Op tag).
    IntDivMod
    /// `clz32 (baseline)`: Leading zero count via `bsr` + `cmove` when `Lzcnt` is absent.
    IntClzBase
    /// `select macro`: Branching `Select` for Float64/Vec or dual-constant/spilled GPR operands.
    SelectMacro
    /// `float macro`: Complex Float64 arithmetic/rounding/comparison/truncation (imm: IR Op tag).
    FloatMacro
    /// `box macro`: NaN-box/unbox value word conversion (imm: IR Op tag / TagKind).
    BoxMacro
    /// `tag macro`: `TagTest`, `ToBoolean`, or `TypeOf` over NaN-boxed value words (imm: IR Op tag / TagKind).
    TagMacro
    /// `check guard`: Inline guard exiting to its descriptor on failure (`CheckTag`, `CheckElementsKind`, `CheckNotHole`, `CheckFunction`, `CheckSameRealm`, `CheckNotDetached`, `CheckBrandRange`).
    CheckGuard
    /// `global/string/data macro`: `DataAddr`, `LoadGlobal`, `StoreGlobal`, `LoadIntrinsic`, `LoadShapePrototype`, or `StringCodeUnit`.
    GlobalMacro
    /// `atomic macro`: Seq-cst 8/16/32/64-bit TypedArray and 64-bit SharedStruct/SharedArray `Op.Atomic`.
    AtomicMacro
    /// `mem macro`: Data-cage TypedArray loads/stores, 4-byte scale-4 elements, `IndexClamp` spills, or dual-spill memory ops.
    MemMacro
    /// `vec macro`: Multi-instruction AVX2/SSE SIMD op (`VecLoad`/`VecStore`/`VecSplat`/`VecReduce*`/`VecSelect`/`VecSh*`/`VecCmp*`/`VecPackSat`/`VecConvert`/`U8*`).
    VecMacro
    /// `poly prop load`: Single-block branchless `cmove` polymorphic own-inline property load (imm: extra run of [shape, off] pairs; A-22 exit on miss).
    LoadPropPoly
    /// `mega prop load`: Single-block 2-way Fibonacci-hash megamorphic property load via `Cx.mega_prop_table` (imm: key_atom; exits IcMiss on miss).
    LoadPropMega
    /// `nop`: Nothing (a placeholder the emitter drops).
    Nop
}

/// Number of `MopX64` variants (tags 0 to MopCount - 1 are contiguous).
export const MopCount: int = 272

/// How a row's operands are laid out, in operand order (`D` a def, `U` a use, `A` an address: a base use and an
/// optional index use, `X` a cage index use, `Var` the selector's operands as the row's line says).
export enum MopShape: u8 {
    /// No operands.
    None
    /// One def.
    D
    /// One use.
    U
    /// A def and a use.
    DU
    /// A def and two uses, in that order (a two-address row's def reuses use 0, operand 1: `DefReuse(v, 1)`).
    DUU
    /// Two uses.
    UU
    /// A def and an address (base, then the index if any).
    DA
    /// A value use and an address (base, then the index if any).
    UA
    /// A def and a cage index (`[r14 + idx*8 + imm]`).
    DX
    /// A value use and a cage index.
    UX
    /// Operands with fixed constraints the row's line names (calls, divides, shifts by `cl`, macros).
    Var
}

/// What a row's immediate holds.
export enum MopImm: u8 {
    /// Nothing.
    None
    /// An immediate operand, a displacement of a cage or `cx` access, a mode or a macro's payload (the line says).
    Value
    /// An address's displacement and scale (`MopDisp`).
    Disp
    /// A condition code (`masm_x64.Cond`'s tag).
    Cond
    /// The callee: a shim, a stub record or a code object, by the line.
    Callee
}

/// The CPU feature a form needs (12 3.4: SSE2 is the baseline; `v2` adds SSE4.1 and POPCNT, `v3` AVX2, BMI1, BMI2 and
/// LZCNT).
export enum MopFeature: u8 {
    /// x86-64 with SSE2.
    Base
    /// SSE4.1 (`v2`).
    Sse41
    /// POPCNT (`v2`).
    Popcnt
    /// LZCNT (`v3`).
    Lzcnt
    /// BMI1 (`v3`).
    Bmi1
    /// BMI2 (`v3`).
    Bmi2
    /// AVX2 through VEX (`v3`).
    Avx2
}

/// The feature level a form needs: 1 the baseline, 2 `v2`, 3 `v3` (12 3.4's sets).
export MopFeature.Level(self): int {
    return match self {
        .Base { 1 }
        .Sse41 | .Popcnt { 2 }
        .Lzcnt | .Bmi1 | .Bmi2 | .Avx2 { 3 }
    }
}

/// One opcode's row.
export struct MopInfo {
    /// The opcode; `MopTable[int(u16(op))].op == op`.
    export op: MopX64
    /// Its name in machine-form text.
    export name: str
    /// Its operand layout.
    export shape: MopShape
    /// What its immediate holds.
    export imm: MopImm
    /// The CPU feature it needs.
    export feature: MopFeature
    /// It may write the flags (a call leaves them undefined; a macro's sequence compares): a selector keeps no flags across it.
    export writes_flags: bool
    /// It reads the flags (`Jcc`, `Setcc`, `Cmov*`, `ExitIf`).
    export reads_flags: bool
    /// It ends a block (`helios_ir.InstTerminator`).
    export terminator: bool
    /// It is a call (its selector sets `InstCallJs` or `InstCallShim` and the clobbers).
    export call: bool
    /// It is a macro opcode HX20 expands.
    export macro: bool
    /// Its def, operand 0, reuses use 0's register, operand 1 (`DefReuse(v, 1)`).
    export two_address: bool
    /// It works on 256-bit registers (so `Vzeroupper` follows before a call or return, 6.10).
    export wide: bool
}

/// The immediate of a `Disp` row: displacement `disp` and index scale `1 << log2_scale` (0 to 3).
export MopDisp(disp: i32, log2_scale: u8): u64 {
    return u64(Trunc[u32](i64(disp))) | (u64(log2_scale & 3) << 32)
}

/// The displacement of a `Disp` immediate.
export MopDispOffset(imm: u64): i32 {
    return Trunc[i32](imm)
}

/// The index scale's log2 of a `Disp` immediate.
export MopDispScale(imm: u64): u8 {
    return Trunc[u8](imm >> 32) & 3
}
