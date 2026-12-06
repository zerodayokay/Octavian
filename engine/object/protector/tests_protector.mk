// Why: validity cell retirement, all 11 built-in protectors, GlobalCellTable state generalization, and stable trusted table bases must behave reliably.
// What: tests for AssumptionTable stub/epoch retirement, all 11 Protector* triggers, GlobalCellTable generalization/relocation, and DepTable/AssumptionTable base stability across growth.
// How: exercises each protector individually and confirms GlobalCellTable slots and base pointers survive table growth.

import oct_base.hash
import oct_heap.word
import oct_platform.vm
import shape

test "L1-24 VC1: a cell breaks once, its dependents' bytes flip, and its number waits for its stubs and the epoch" (sys: &System) {
    Assert(Layer() >= 7)
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var deps := try DepTable.New(1024, 64)
    defer deps.Release()

    // CT12.2: committed bytes read DepUnvalidated, never DepValid, and an out-of-range index masks.
    Assert(deps.CommittedLen() == 64 && deps.Get(0) == DepUnvalidated && deps.Get(1000) == DepUnvalidated)
    try deps.EnsureCommitted(150)
    Assert(deps.CommittedLen() == 256 && deps.Get(150) == DepUnvalidated)

    var at := try AssumptionTable.New(&a, 1024, 512)
    defer at.Release()
    c1 := try at.AllocCell()
    c2 := try at.AllocCell()
    Assert(c1 >= DynamicCellBase && c2 == c1 +% 1 && at.IsValid(c1) && at.ReadWord(c1) == CellValid)
    Assert(at.ReadWord(0xFFFF_0000 +% c1) == CellValid)
    Assert(!at.IsValid(0xFFFF_FFFF) && !at.IsValid(c2 +% 1))

    c1s := [c1]
    c2s := [c2]
    both := [c1, c2]
    Assert(try at.ValidateCode(mut deps, 10, 1, c1s[0..1]))
    Assert(try at.ValidateCode(mut deps, 20, 1, c2s[0..1]))
    Assert(try at.ValidateCode(mut deps, 30, 1, both[0..2]))
    Assert(try at.AddDependent(c1, 30, 1)) // a repeat is listed once
    Assert(deps.Get(10) == DepValid && deps.Get(20) == DepValid && deps.Get(30) == DepValid)

    // A stub naming c1 keeps its number from reuse.
    Assert(at.RetainStub(c1) && at.LiveStubCount(c1) == 1)

    // Breaking c1 flips exactly its dependents (10 and 30) and gives a fresh cell in its place; once only.
    fresh := try at.ReplaceCell(c1, &deps, 5)
    Assert(fresh != c1 && fresh != c2 && !at.IsValid(c1) && at.ReadWord(c1) != CellValid && at.IsValid(fresh))
    Assert(deps.Get(10) == DepInvalid && deps.Get(30) == DepInvalid && deps.Get(20) == DepValid)
    Assert(!at.InvalidateCell(c1, &deps, 5))
    Assert(!(try at.ValidateCode(mut deps, 11, 1, c1s[0..1])) && deps.Get(11) == DepInvalid)

    // Not reused while the stub lives, nor before the epoch passes the one it broke in.
    Assert((try at.ReclaimRetired(6)) == 0)
    at.ReleaseStub(c1)
    Assert((try at.ReclaimRetired(5)) == 0)
    Assert((try at.ReclaimRetired(6)) == 1)
    Assert(try at.AllocCell() == c1 && at.IsValid(c1))

    // A-20: once code 20's dependents are removed, breaking c2 leaves its byte alone; the edge's slot is reused.
    try at.RemoveCodeDependents(20)
    try at.RemoveCodeDependents(20)
    Assert(at.InvalidateCell(c2, &deps, 7) && deps.Get(20) == DepValid)
    c3 := try at.AllocCell()
    c3s := [c3]
    Assert(try at.ValidateCode(mut deps, 40, 2, c3s[0..1]))
    try at.RemoveCodeDependents(30)
    Assert(at.InvalidateCell(c3, &deps, 8) && deps.Get(40) == DepInvalid)
}

/// What each VC6 protector watches in these tests, with targets and keys sharing as the real ones do: four protectors
/// watch `Symbol.iterator` (key 2001) on four prototypes, two watch `Symbol.species` (2002) on two constructors.
struct ProtectorCase {
    id: u32
    target: u64
    key: u32
    indexed: bool
}

const ProtectorCases: [11]ProtectorCase = [
    ProtectorCase(id: ProtectorNoElements, target: 1001, key: 0, indexed: true),
    ProtectorCase(id: ProtectorArrayIterator, target: 1001, key: 2001, indexed: false),
    ProtectorCase(id: ProtectorArraySpecies, target: 1101, key: 2002, indexed: false),
    ProtectorCase(id: ProtectorTypedArraySpecies, target: 1102, key: 2002, indexed: false),
    ProtectorCase(id: ProtectorPromiseThen, target: 1004, key: 2003, indexed: false),
    ProtectorCase(id: ProtectorStringIterator, target: 1005, key: 2001, indexed: false),
    ProtectorCase(id: ProtectorMapIterator, target: 1006, key: 2001, indexed: false),
    ProtectorCase(id: ProtectorSetIterator, target: 1007, key: 2001, indexed: false),
    ProtectorCase(id: ProtectorRegExpExec, target: 1008, key: 2004, indexed: false),
    ProtectorCase(id: ProtectorStringToPrimitive, target: 0, key: 2005, indexed: false),
    ProtectorCase(id: ProtectorConcatSpreadable, target: 0, key: 2006, indexed: false),
]

/// Registers every case, then checks that defines elsewhere leave protector `id` intact, and that the define of its
/// own fact breaks it, and only it, and flips the bytes of code that depends on it (VC6, VC1). True if all hold.
CheckProtector(sys: &System, id: u32): vm.Error!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var deps := try DepTable.New(512, 64)
    defer deps.Release()
    var at := try AssumptionTable.New(&a, 1024, 512)
    defer at.Release()
    var reg := try ProtectorRegistry.New(&a)
    defer reg.Release()
    for c in ProtectorCases {
        registered := if c.indexed {
            try reg.RegisterIndexedTarget(c.target, c.id)
        } else if c.target == 0 {
            try reg.RegisterWatchedKey(c.key, c.id)
        } else {
            try reg.RegisterWatchedProperty(c.target, c.key, c.id)
        }
        if !registered {
            return false
        }
    }
    if !reg.IsWatchedKey(2005) || !reg.IsWatchedKey(2006) || reg.IsWatchedKey(2001) {
        return false
    }
    c := ProtectorCases[Cast[int](id)]
    ids := [id]
    if !(try at.ValidateCode(mut deps, 7, 1, ids[0..1])) {
        return false
    }

    // Defines that are not this protector's fact: its key on another object, another key on its object, an indexed
    // add to another object. None breaks it.
    var stray: u32 = 0
    if c.indexed {
        stray = reg.OnDefineIndexedProperty(4242, mut at, &deps, 1) | (reg.OnDefineProperty(c.target, 2003, mut at, &deps, 1) & (u32(1) << id))
    } else if c.target != 0 {
        stray = reg.OnDefineProperty(4242, c.key, mut at, &deps, 1) | reg.OnDefineProperty(c.target, 9999, mut at, &deps, 1)
    }
    if stray != 0 || !IsProtectorIntact(&at, id) || deps.Get(7) != DepValid {
        return false
    }

    broken := if c.indexed {
        reg.OnDefineIndexedProperty(c.target, mut at, &deps, 2)
    } else {
        reg.OnDefineProperty(if c.target == 0 { u64(4242) } else { c.target }, c.key, mut at, &deps, 2)
    }
    if broken != (u32(1) << id) || IsProtectorIntact(&at, id) || deps.Get(7) != DepInvalid {
        return false
    }
    for other in 0..ProtectorCount {
        if other != id && !IsProtectorIntact(&at, other) {
            return false
        }
    }
    // A broken protector stays broken for the realm (VC1, VC6).
    return (try at.ReclaimRetired(100)) == 0 && !IsProtectorIntact(&at, id) && !BreakProtector(id, mut at, &deps, 3) && !BreakProtector(ProtectorCount, mut at, &deps, 3)
}

test "L1-24 VC6 no-elements breaks on an indexed add to Array.prototype, not to other objects" (sys: &System) {
    Assert(try CheckProtector(sys, ProtectorNoElements))
}

test "L1-24 VC6 array-iterator breaks on Array.prototype[Symbol.iterator], not on another prototype's" (sys: &System) {
    Assert(try CheckProtector(sys, ProtectorArrayIterator))
}

test "L1-24 VC6 array-species breaks on Array[Symbol.species], not on %TypedArray%'s" (sys: &System) {
    Assert(try CheckProtector(sys, ProtectorArraySpecies))
}

test "L1-24 VC6 typed-array-species breaks on %TypedArray%[Symbol.species], not on Array's" (sys: &System) {
    Assert(try CheckProtector(sys, ProtectorTypedArraySpecies))
}

test "L1-24 VC6 promise-then breaks on Promise.prototype.then" (sys: &System) {
    Assert(try CheckProtector(sys, ProtectorPromiseThen))
}

test "L1-24 VC6 string-iterator breaks on String.prototype[Symbol.iterator] alone" (sys: &System) {
    Assert(try CheckProtector(sys, ProtectorStringIterator))
}

test "L1-24 VC6 map-iterator breaks on Map.prototype[Symbol.iterator] alone" (sys: &System) {
    Assert(try CheckProtector(sys, ProtectorMapIterator))
}

test "L1-24 VC6 set-iterator breaks on Set.prototype[Symbol.iterator] alone" (sys: &System) {
    Assert(try CheckProtector(sys, ProtectorSetIterator))
}

test "L1-24 VC6 regexp-exec breaks on RegExp.prototype.exec" (sys: &System) {
    Assert(try CheckProtector(sys, ProtectorRegExpExec))
}

test "L1-24 VC6 string-to-primitive breaks when any object defines Symbol.toPrimitive" (sys: &System) {
    Assert(try CheckProtector(sys, ProtectorStringToPrimitive))
}

test "L1-24 VC6 concat-spreadable breaks when any object defines Symbol.isConcatSpreadable" (sys: &System) {
    Assert(try CheckProtector(sys, ProtectorConcatSpreadable))
}

test "L1-24 VC7: a global cell generalizes monotonically, its validity cell is replaced on reassignment, lookups are keyed" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var deps := try DepTable.New(512, 64)
    defer deps.Release()
    var at := try AssumptionTable.New(&a, 1024, 512)
    defer at.Release()
    var gt := try GlobalCellTable.New(&a, hash.Secret.New(0xAAAA_BBBB_CCCC_DDDD, 0x1111_3333_5555_7777))
    defer gt.Release()

    // Declared, then initialized: Uninitialized -> Constant, with a fresh validity cell.
    c0 := try gt.Define(500, word.Uninitialized, shape.AttrDefaultData, 0, mut at)
    Assert(c0.cell.state == GlobalCellState.Uninitialized && at.IsValid(c0.cell.validity_cell))
    c1 := try gt.Write(500, word.BoxInt32(42), 0, mut at, &deps, 1)
    vc1 := c1.cell.validity_cell
    Assert(c1.slot == c0.slot && c1.cell.state == GlobalCellState.Constant && !at.IsValid(c0.cell.validity_cell) && at.IsValid(vc1))
    vc1s := [vc1]
    Assert(try at.ValidateCode(mut deps, 30, 1, vc1s[0..1]))

    // The same value again keeps Constant; a new int32 is a reassignment: the cell's validity cell is replaced, and
    // code that folded 42 is invalidated (VC7).
    Assert((try gt.Write(500, word.BoxInt32(42), 0, mut at, &deps, 2)).cell.validity_cell == vc1 && deps.Get(30) == DepValid)
    c2 := try gt.Write(500, word.BoxInt32(99), 0, mut at, &deps, 3)
    vc2 := c2.cell.validity_cell
    Assert(c2.cell.state == GlobalCellState.ConstantType && c2.cell.value_kind == GlobalValueKind.Int32)
    Assert(vc2 != vc1 && !at.IsValid(vc1) && at.IsValid(vc2) && deps.Get(30) == DepInvalid)
    // ConstantType holds for more int32s, then a double makes it Mutable, which has no validity cell.
    Assert((try gt.Write(500, word.BoxInt32(7), 0, mut at, &deps, 4)).cell.validity_cell == vc2)
    c3 := try gt.Write(500, word.Box(3.5), 0, mut at, &deps, 5)
    Assert(c3.cell.state == GlobalCellState.Mutable && c3.cell.validity_cell == InvalidCellId && !at.IsValid(vc2))
    Assert((try gt.Write(500, word.Null, 0, mut at, &deps, 6)).cell.state == GlobalCellState.Mutable)

    // A validated redefinition starts the cell over in its slot, with a fresh validity cell.
    re := try gt.Redefine(500, word.BoxInt32(1), shape.AttrWritable, 0, mut at, &deps, 7)
    Assert(re.slot == c0.slot && re.cell.state == GlobalCellState.Constant && at.IsValid(re.cell.validity_cell))
    Assert(gt.ReadAt(c0.slot).Must().val == word.BoxInt32(1) && gt.LiveCount() == 1)

    // A non-writable cell refuses writes; a non-configurable one refuses deletion; a deleted key is gone.
    _ = try gt.Define(501, word.BoxInt32(7), shape.AttrConfigurable, 0, mut at)
    var ro := false
    _ = gt.Write(501, word.BoxInt32(8), 0, mut at, &deps, 8) else { ro = true }
    Assert(ro && !gt.Delete(500, mut at, &deps, 8))
    d := gt.Lookup(501).Must()
    Assert(gt.Delete(501, mut at, &deps, 8) && gt.Lookup(501).IsNone() && gt.ReadAt(d.slot).IsNone())
    Assert(!at.IsValid(d.cell.validity_cell) && gt.LiveCount() == 1)

    // A hundred bindings, each found by key.
    for k in 0..100 {
        _ = try gt.Define(Trunc[u32](1000 + k), word.BoxInt32(Trunc[i32](k)), shape.AttrDefaultData, 0, mut at)
    }
    for k in 0..100 {
        Assert(gt.Lookup(Trunc[u32](1000 + k)).Must().cell.val == word.BoxInt32(Trunc[i32](k)))
    }
    Assert(gt.Lookup(2000).IsNone() && gt.LiveCount() == 101)
}

test "objects-core Q6 VC7: global cells are 24-byte trusted-space records whose slots stay put as the table grows" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var deps := try DepTable.New(512, 64)
    defer deps.Release()
    var at := try AssumptionTable.New(&a, 4096, 512)
    defer at.Release()
    var gt := try GlobalCellTable.New(&a, hash.Secret.New(0x0102_0304_0506_0708, 0x1112_1314_1516_1718))
    defer gt.Release()
    Assert(SizeOf[GlobalPropertyCell]() == 24)
    // Past the first commit (128 records) the table doubles; every cell keeps its slot and value, and the slot is the
    // masked index a compiled load uses.
    for k in 0..300 {
        c := try gt.Define(Trunc[u32](5000 + k), word.BoxInt32(Trunc[i32](k)), shape.AttrDefaultData, 0, mut at)
        Assert(c.slot == Trunc[u32](k))
    }
    for k in 0..300 {
        Assert(gt.ReadAt(Trunc[u32](k)).Must().val == word.BoxInt32(Trunc[i32](k)) && gt.Lookup(Trunc[u32](5000 + k)).Must().slot == Trunc[u32](k))
    }
    // A slot past the defined cells reads none, though the table has committed records there.
    Assert(gt.ReadAt(300).IsNone() && gt.ReadAt(0xFFFF_FFFF).IsNone())
    // Writes through the grown table generalize as before (VC7).
    w := try gt.Write(5299, word.BoxInt32(1), 0, mut at, &deps, 1)
    Assert(w.slot == 299 && w.cell.state == GlobalCellState.ConstantType)
}

test "RL1: the dependency and state bases are entry 0's address and stay put while their tables grow (12 3.9, VC1)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var deps := try DepTable.New(1 << 20, 256)
    defer deps.Release()
    base := deps.BaseAddr()
    // 3.9's `[deps_base + i]` is the byte ReadCodeDep(i) reads, in the first block and in one committed after it.
    for i in [u32(0), 1, 255] {
        Assert(base + u64(i) == deps.tbl.EntryAddr(i))
    }
    try deps.EnsureCommitted(70_000)
    Assert(deps.CommittedLen() > 70_000 && deps.BaseAddr() == base && base + 70_000 == deps.tbl.EntryAddr(70_000))

    var at := try AssumptionTable.New(&a, 1 << 20, 512)
    defer at.Release()
    states := at.StatesBase()
    Assert(states == at.states.EntryAddr(0) && states + 4 * 300 == at.states.EntryAddr(300))
    // Past the 512 committed cells the table grows in place: the base generated code holds is still cell 0's.
    for _ in 0..600 {
        _ = try at.AllocCell()
    }
    Assert(at.CommittedLen() >= 1024 && at.StatesBase() == states && states + 4 * 800 == at.states.EntryAddr(800))
}

test "L-412: relocation rewrites a non-writable cell without changing its VC7 metadata or dependents" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var deps := try DepTable.New(512, 64)
    defer deps.Release()
    var at := try AssumptionTable.New(&a, 1024, 512)
    defer at.Release()
    var gt := try GlobalCellTable.New(&a, hash.Secret.New(0xAAAA_BBBB_CCCC_DDDD, 0x1111_3333_5555_7777))
    defer gt.Release()

    old := word.EncodeObjectUnchecked(11)
    moved := word.EncodeObjectUnchecked(22)
    made := try gt.Define(700, old, shape.AttrEnumerable, 91, mut at)
    vc := [made.cell.validity_cell]
    Assert(try at.ValidateCode(mut deps, 30, 1, vc[..]))
    Assert(gt.ValueAt(made.slot) == old && gt.RewriteValue(made.slot, moved))
    cell := gt.ReadAt(made.slot).Must()
    Assert(cell.val == moved && cell.key == made.cell.key && cell.attrs == made.cell.attrs && !cell.deleted)
    Assert(cell.state == made.cell.state && cell.value_kind == made.cell.value_kind && cell.shape_id == made.cell.shape_id)
    Assert(cell.validity_cell == vc[0] && at.IsValid(vc[0]) && deps.Get(30) == DepValid)

    tdz := try gt.Define(701, word.Uninitialized, 0, 0, mut at)
    dead := try gt.Define(702, old, shape.AttrConfigurable, 91, mut at)
    Assert(gt.Delete(702, mut at, &deps, 1) && gt.Len() == 3 && gt.LiveCount() == 2)
    Assert(gt.ValueAt(tdz.slot) == word.Uninitialized)
    Assert(gt.ValueAt(dead.slot) == word.Undefined && !gt.RewriteValue(dead.slot, moved))
    Assert(gt.ValueAt(gt.Len()) == word.Undefined && !gt.RewriteValue(gt.Len(), moved))
}
