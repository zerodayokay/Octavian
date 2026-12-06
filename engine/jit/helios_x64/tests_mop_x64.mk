// Why: verifies structural consistency of MopX64 and MopTable across tags, names,
// feature levels, shapes, immediate types, and CPU flag read/write metadata.
// What: 3 tests plus MopKeepsFlags and MopWritesFlags verification lists.
// How: cross-checks every MopTable row against x86-64 SDM flag semantics and packing.

test "R6 opcode table: one row per opcode in tag order, names unique and found by name" {
    Assert(MopTable.Len() == MopCount)
    for i in 0..MopCount {
        row := MopTable[i]
        Assert(int(u16(row.op)) == i)
        found := MopFromName(row.name) else { MopX64.Nop }
        Assert(found == row.op)
        info := MopInfoOfTag(Trunc[u16](i)) else { MopInfoOf(MopX64.Nop) }
        Assert(info.op == row.op)
    }
    Assert(MopInfoOfTag(Trunc[u16](MopCount)).IsNone() && MopFromName("NoSuchOp").IsNone())
}

test "R6 opcode table: flags, CPU features, layouts and the displacement packing are consistent" {
    for i in 0..MopCount {
        row := MopTable[i]
        // A 256-bit form needs AVX2 (`v3`); a two-address form has a def and a use to reuse.
        if row.wide {
            Assert(row.feature == MopFeature.Avx2)
        }
        if row.two_address {
            Assert(row.shape == MopShape.DU || row.shape == MopShape.DUU || row.shape == MopShape.Var)
        }
        // A call is a macro opcode; an address row's immediate is a displacement.
        if row.call {
            Assert(row.macro && row.shape == MopShape.Var)
        }
        if row.shape == MopShape.DA || row.shape == MopShape.UA {
            Assert(row.imm == MopImm.Disp)
        }
        // A condition-code immediate is read from the flags.
        if row.imm == MopImm.Cond {
            Assert(row.reads_flags)
        }
    }
    // BMI2's shifts leave the flags alone; the legacy ones write them.
    Assert(!MopInfoOf(MopX64.Shlx32).writes_flags && MopInfoOf(MopX64.Shl32).writes_flags)
    Assert(MopInfoOf(MopX64.Shlx64).feature.Level() == 3 && MopInfoOf(MopX64.Pmulld).feature.Level() == 2)
    Assert(MopInfoOf(MopX64.Roundsd).feature == MopFeature.Sse41 && MopInfoOf(MopX64.Add64).feature.Level() == 1)
    Assert(MopInfoOf(MopX64.Jcc).terminator && MopInfoOf(MopX64.Jcc).reads_flags && MopInfoOf(MopX64.Return).terminator)
    Assert(MopInfoOf(MopX64.CallJs).call && MopInfoOf(MopX64.ExitIf).macro && !MopInfoOf(MopX64.ExitIf).terminator)
    Assert(MopInfoOf(MopX64.Vzeroupper).feature == MopFeature.Avx2 && MopInfoOf(MopX64.VPaddd).wide)
    d := MopDisp(-24, 3)
    Assert(MopDispOffset(d) == -24 && MopDispScale(d) == 3)
    Assert(MopDispOffset(MopDisp(0x7FFF_FFFF, 0)) == 0x7FFF_FFFF && MopDispScale(MopDisp(5, 0)) == 0)
}

// Rows that leave every flag alone (Intel SDM vol. 2, each instruction's "Flags Affected": none), so a selector may
// keep a compare's flags across them.
const MopKeepsFlags: []MopX64 = [
    MopX64.Mov32, MopX64.Mov64, MopX64.Mov32I, MopX64.Mov64I, MopX64.Movzx8, MopX64.Movsx16, MopX64.Movsxd,
    MopX64.Load8Zx, MopX64.Load64, MopX64.Store32, MopX64.Lea32, MopX64.Lea64, MopX64.LoadCage64, MopX64.StoreCage64,
    MopX64.DecodeCage, MopX64.LoadCx64, MopX64.StoreCx64, MopX64.Not32, MopX64.Not64, MopX64.Cdq, MopX64.Cqo,
    MopX64.Bswap32, MopX64.Bswap64, MopX64.Shlx32, MopX64.Sarx64, MopX64.Shrx64, MopX64.Cmov32, MopX64.Cmov64,
    MopX64.Setcc, MopX64.Xchg32, MopX64.Xchg64, MopX64.Mfence, MopX64.Lfence, MopX64.Pause, MopX64.Jmp, MopX64.Jcc,
    MopX64.Movsd, MopX64.MovsdLoad, MopX64.MovqToXmm, MopX64.Addsd, MopX64.Sqrtsd, MopX64.Cvtsi2sd32,
    MopX64.Cvttsd2si32, MopX64.Xorpd, MopX64.Roundsd, MopX64.Paddd, MopX64.Pblendvb, MopX64.VPaddd, MopX64.Vzeroupper,
    MopX64.ExitIf, MopX64.Exit,
]

// Rows that write or leave undefined some flag (SDM "Flags Affected"; a call leaves them all undefined; a macro whose
// sequence compares or adds), so a selector keeps no flags across them.
const MopWritesFlags: []MopX64 = [
    MopX64.Add32, MopX64.Sub64, MopX64.And32I, MopX64.Xor64, MopX64.Imul32, MopX64.Imul64I, MopX64.Mul64Wide,
    MopX64.Idiv32, MopX64.Div64, MopX64.Neg32, MopX64.Shl32, MopX64.Sar64I, MopX64.Rol32, MopX64.Ror64I,
    MopX64.Andn32, MopX64.Tzcnt32, MopX64.Lzcnt64, MopX64.Popcnt32, MopX64.Bsf32, MopX64.Bsr64, MopX64.Bt64,
    MopX64.Cmp32, MopX64.Cmp64I, MopX64.Test32, MopX64.Test64I, MopX64.Cmp64M, MopX64.LockXadd32, MopX64.LockCmpxchg64,
    MopX64.Ucomisd, MopX64.JmpTable, MopX64.CallJs, MopX64.CallFast, MopX64.CallShim, MopX64.CallStub, MopX64.Barrier,
    MopX64.AllocInline, MopX64.CheckShape, MopX64.Poll, MopX64.PostCall, MopX64.DepTest, MopX64.Return, MopX64.ReturnSentinel,
    MopX64.Switch,
]

test "review M1: each row's flag effect matches the SDM; every call and every comparing macro writes the flags" {
    for op in MopKeepsFlags {
        Assert(!MopInfoOf(op).writes_flags)
    }
    for op in MopWritesFlags {
        Assert(MopInfoOf(op).writes_flags)
    }
    for i in 0..MopCount {
        row := MopTable[i]
        if row.call {
            Assert(row.writes_flags)
        }
    }
}
