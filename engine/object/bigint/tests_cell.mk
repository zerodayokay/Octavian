// Why: BigInt cells must match their instance-type layout, enforce the limb limit, and fail heap verification on invalid encodings.
// What: tests covering BigInt layout/normalization, BigIntTooBig rejection, and planted leading-zero or negative-zero verification failures.
// How: runs inside WithEnv using WalkWithBigIntCheck to verify both normal allocation and planted invariant violations.

import cell
import oct_heap.walk
import tuning

/// True when BigInt `idx` holds exactly `negative` and `mag`, a normalized magnitude.
Holds(env: &Env, idx: u32, negative: bool, mag: []u64): bool {
    cl := CellsOf(&*env.h)
    n := cl.LimbCount(idx)
    if !cl.IsBigInt(idx) || cl.IsNegative(idx) != negative || n != Cast[u64](mag.Len()) {
        return false
    }
    var buf: [8]u64 = [0; 8]
    if mag.Len() > 8 || !cl.LoadLimbs(idx, n, mut buf[0..8]) {
        return false
    }
    for i in 0..mag.Len() {
        if buf[i] != mag[i] || cl.Limb(idx, n, Cast[u64](i)) != mag[i] {
            return false
        }
    }
    return true
}

LayoutBody(env: mut Env, ck: mut Checks) {
    // The row this module registers sizes a cell as 16 + 8n bytes from the count at byte 8 (O1).
    d := env.types.Get(cell.InstanceInternalBigInt)
    ck.That(d.CellSize(0) == HeaderBytes && CellSize(0) == 16 && CellSize(3) == 40)
    ck.That((d.VarBytes(3) else { 0 }) == 24 && (d.VarBytes(0) else { 1 }) == 0)
    ck.That(FormBigInt == 137 && OffLimbCount == 8 && OffLimbCountHigh == 12 && OffLimbs == 16)

    // NewBigInt normalizes: leading zero limbs dropped, zero positive (BG1).
    mag: [4]u64 = [7, 0xFFFF_FFFF_FFFF_FFFF, 0, 0]
    x := NewBigInt(mut *env.h, true, mag[0..4]) else {
        ck.That(false)
        return
    }
    ck.That(Holds(&*env, x, true, mag[0..2]))
    zeros: [3]u64 = [0, 0, 0]
    z := NewBigInt(mut *env.h, true, zeros[0..3]) else {
        ck.That(false)
        return
    }
    ck.That(Holds(&*env, z, false, zeros[0..0]))
    one := NewBigInt(mut *env.h, false, mag[0..1]) else {
        ck.That(false)
        return
    }
    ck.That(Holds(&*env, one, false, mag[0..1]))
    // Word 1's high half is 0.
    cl := CellsOf(&*env.h)
    ck.That(cl.bt.CellLoadRef32(cl.c, x, CellSize(2), OffLimbCountHigh) == 0)
    // A multi-limb result past one pack of the result copy (64 limbs) keeps every limb.
    var long: [150]u64 = [0; 150]
    for i in 0..150 {
        long[i] = Cast[u64](i) *% 0x9E37_79B9_7F4A_7C15 +% 1
    }
    y := NewBigInt(mut *env.h, false, long[0..150]) else {
        ck.That(false)
        return
    }
    var back: [150]u64 = [0; 150]
    cl2 := CellsOf(&*env.h)
    ck.That(cl2.LimbCount(y) == 150 && cl2.LoadLimbs(y, 150, mut back[0..150]))
    var same := true
    for i in 0..150 {
        same = same && back[i] == long[i]
    }
    ck.That(same)
}

test "BG1: the BigInt cell's layout, its row, and NewBigInt's normalization" (sys: &System) {
    Assert(WithEnv(sys, LayoutBody).AllHeld())
}

LimitBody(env: mut Env, ck: mut Checks) {
    before := WalkWithBigIntCheck(&*env) else {
        ck.That(false)
        return
    }
    // BG2: past the limit the allocation fails with the RangeError's value, and nothing was allocated.
    ck.That(Kind(AllocBigInt(mut *env.h, false, tuning.BigIntMaxLimbs + 1)) == 1)
    ck.That(Kind(AllocBigInt(mut *env.h, true, 0xFFFF_FFFF)) == 1)
    after := WalkWithBigIntCheck(&*env) else {
        ck.That(false)
        return
    }
    ck.That(before.Ok() && after.Ok() && after.cells == before.cells)
    // At the limit and below, the count passes (the allocation itself is the large-object space's).
    ck.That(Kind(AllocBigInt(mut *env.h, false, 1)) == 0)
    ck.That(tuning.BigIntMaxLimbs == 1 << 24)
}

test "BG2: a BigInt past 2^24 limbs is BigIntTooBig with nothing allocated" (sys: &System) {
    Assert(WithEnv(sys, LimitBody).AllHeld())
}

/// The BigInts a verify test plants into: a three-limb negative one, zero and one.
struct Planted {
    multi: u32
    zero: u32
}

Plant(env: mut Env): ?Planted {
    mag: [3]u64 = [1, 2, 3]
    m := NewBigInt(mut *env.h, true, mag[0..3]) else {
        return none
    }
    z := NewBigInt(mut *env.h, false, mag[0..0]) else {
        return none
    }
    return some(Planted(multi: m, zero: z))
}

LeadingZeroBody(env: mut Env, ck: mut Checks) {
    p := Plant(mut *env) else {
        ck.That(false)
        return
    }
    // A clean heap first: the BigInt row sizes the cells right, and normalized cells pass.
    clean := WalkWithBigIntCheck(&*env) else {
        ck.That(false)
        return
    }
    ck.That(clean.Ok())
    cl := CellsOf(&*env.h)
    ck.That(CheckBigIntCell(cl.c, cl.bt, p.multi) == VerifyOk && CheckBigIntCell(cl.c, cl.bt, p.zero) == VerifyOk)
    // Plant a leading zero limb: HV1 reports BG1 at that cell through check_object.
    ck.That(env.h.StoreRaw64(p.multi, CellSize(3), OffLimbs + 16, 0))
    r := WalkWithBigIntCheck(&*env) else {
        ck.That(false)
        return
    }
    ck.That(r.fault == walk.Fault.ObjectCheck && r.at == p.multi && r.detail == VerifyFailBG1 && r.failures == 1)
}

test "BG1: HV1 reports a planted leading zero limb through check_object" (sys: &System) {
    Assert(WithEnv(sys, LeadingZeroBody).AllHeld())
}

NegativeZeroBody(env: mut Env, ck: mut Checks) {
    p := Plant(mut *env) else {
        ck.That(false)
        return
    }
    clean := WalkWithBigIntCheck(&*env) else {
        ck.That(false)
        return
    }
    ck.That(clean.Ok())
    // Plant a negative zero: HV1 reports BG1 at that cell.
    cl := CellsOf(&*env.h)
    ck.That(cl.bt.CellStoreAux8(cl.c, p.zero, HeaderBytes, FlagNegative))
    r := WalkWithBigIntCheck(&*env) else {
        ck.That(false)
        return
    }
    ck.That(r.fault == walk.Fault.ObjectCheck && r.at == p.zero && r.detail == VerifyFailBG1 && r.failures == 1)
    // A count past BG2's limit is BG2's code, found before any limb is read.
    ck.That(env.h.StoreRaw32(p.multi, CellSize(3), OffLimbCount, Trunc[u32](tuning.BigIntMaxLimbs + 1)))
    ck.That(CheckBigIntCell(cl.c, cl.bt, p.multi) == VerifyFailBG2)
}

test "BG1: HV1 reports a planted negative zero through check_object" (sys: &System) {
    Assert(WithEnv(sys, NegativeZeroBody).AllHeld())
}
