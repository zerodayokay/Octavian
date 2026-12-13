// Why: Verify the generated `PropStart` plan, `Install`/`InstallRealm`, `CheckInstall`, and feature-gated intrinsics across realms.
// What: `TestIntrinsicHeap`, `TestAtom`, `IntrinsicCell`, `MadeOf`, and five `test` blocks covering plan partitioning, multi-realm isolation, OOM/bad-plan handling, `ShadowRealm`, and `SharedArray`.
// How: Runs `Install`, `InstallRealm`, and `CheckInstall` over a bump-allocated cage-block test heap under normal, fault-injected, and constrained-memory setups.

import builtins.gens
import builtins.table
import oct_base.hash
import oct_heap.cage
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.symbol
import oct_platform.vm

/// A test atom: FNV-1a of the name bytes with the top bit set, so no atom is 0 (the first test checks the table's
/// names give distinct atoms).
TestAtomBytes(name: []u8): u32 {
    var h: u32 = 0x811C_9DC5
    for b in name {
        h = (h ^ u32(b)) *% 0x0100_0193
    }
    return h | 0x8000_0000
}

TestAtom(name: str): u32 {
    return TestAtomBytes(name.AsBytes())
}

/// An IntrinsicHeap over one committed cage block for installer tests: cells are bumped in the block, atoms use
/// TestAtom and native `i` is function index TestNativeBase + i, standing in for the runtime allocator, atom
/// table and the cluster's natives. Methods are made in subspace `subspace`, the realm's being installed.
view struct TestHeap {
    c: &cage.Cage
    ss: &shape.ShapeSpace
    limit: u32
    next: u32
    subspace: u16
}

/// The cage blocks the installer tests commit: three realms' intrinsics and method objects.
const TestBlocks: u64 = 12
// Four independent subspaces install the full property table, including
// transitions for every RegExp constructor accessor and its aliases.
const MultiRealmShapes: u32 = 8192

/// Test cage index for well-known symbol `id` (distinct from TestAtom, which sets bit 31).
TestWellKnownSymIdx(id: symbol.WellKnownId): u32 {
    return 0x1000_0000 +% u32(id)
}

/// The function index the test heap gives native 0.
const TestNativeBase: u32 = 0x100

TestHeap.New(c: &cage.Cage, ss: &shape.ShapeSpace, start: u32, blocks: u32): TestHeap from c, ss {
    granules := Trunc[u32](cage.BlockSize >> 3) *% blocks
    return TestHeap(
        c: c,
        ss: ss,
        limit: start +% granules,
        next: start,
        subspace: 0,
    )
}

/// The byte size of a cell of shape record `rec`.
CellBytes(rec: &trusted.ShapeRecord): u64 {
    return cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
}

impl gens.IntrinsicHeap for TestHeap {
    Atom(mut self, name: str): ?u32 {
        return some(TestAtom(name))
    }

    NewObject(mut self, shape_id: u32, rec: &trusted.ShapeRecord, internal: []word.Value): ?u32 {
        size := CellBytes(rec)
        granules := Trunc[u32](size >> 3)
        // No cell crosses a cage block, so a cell that would is bumped to the next block's start.
        per_block := Trunc[u32](cage.BlockSize >> 3)
        room := per_block -% (self.next % per_block)
        var idx := self.next
        if granules > room {
            idx = idx +% room
        }
        if idx > self.limit || granules > self.limit -% idx || internal.Len() != Cast[int](rec.internal_words) {
            return none
        }
        self.next = idx +% granules
        if !cell.InitObjectHeader(self.c, BlockOf(idx), idx, size, shape_id, 0, 0, 0, 0) {
            return none
        }
        // Word j after the header is internal word j, then slot j - internal_words.
        for j in 0..(u32(rec.internal_words) +% u32(rec.inline_cap)) {
            w := if j < u32(rec.internal_words) { internal[Cast[int](j)] } else { word.Undefined }
            if !self.SetWord(idx, rec, j, w) {
                return none
            }
        }
        return some(idx)
    }

    NewMethod(mut self, native: u32, name: str, length: u8, constructor: bool): ?word.Value {
        return self.NewMethodBytes(native, name.AsBytes(), length, constructor)
    }

    NewMethodBytes(mut self, native: u32, name: []u8, length: u8, constructor: bool): ?word.Value {
        // ECMA-262 10.3.4 as runtime.NewBuiltinFunction lays it out: a function root, then `length` and `name`.
        t := if constructor { cell.InstanceFunction } else { cell.InstanceMethodFunction }
        key := shape.MakeRootShapeKey(t, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 2, 3, self.subspace, 0)
        root := self.ss.GetOrCreateRootShape(none, key) else {
            return none
        }
        with_length := self.ss.AddDataProperty(root, TestAtom("length"), shape.AttrConfigurable) else {
            return none
        }
        sid := self.ss.AddDataProperty(with_length, TestAtom("name"), shape.AttrConfigurable) else {
            return none
        }
        rec := self.ss.GetShape(sid)
        words: [3]word.Value = [u64(self.NativeIndex(native)), 0, word.Undefined]
        obj := self.NewObject(sid, &rec, &words) else {
            return none
        }
        name_word := word.EncodeString(TestAtomBytes(name)) else {
            return none
        }
        if !self.InitSlot(obj, &rec, 0, word.BoxInt32(i32(length))) || !self.InitSlot(obj, &rec, 1, name_word) {
            return none
        }
        return word.EncodeObject(obj)
    }

    NewAccessorPair(mut self, getter: word.Value, setter: word.Value): ?word.Value {
        granules := Trunc[u32](prop.AccessorPairBytes >> 3)
        per_block := Trunc[u32](cage.BlockSize >> 3)
        room := per_block -% (self.next % per_block)
        var idx := self.next
        if granules > room {
            idx = idx +% room
        }
        if idx > self.limit || granules > self.limit -% idx {
            return none
        }
        self.next = idx +% granules
        bounds := BlockOf(idx)
        if !self.c.InitWord0(bounds, idx, prop.AccessorPairBytes, u32(cell.InstanceInternalAccessorPair), 0, 0, 0) {
            return none
        }
        if !self.c.InitValueSlot(bounds, idx, prop.AccessorPairBytes, 8, getter) || !self.c.InitValueSlot(bounds, idx, prop.AccessorPairBytes, 16, setter) {
            return none
        }
        return word.EncodeObject(idx)
    }

    AccessorPairParts(&self, pair: u32): ?(get: word.Value, set: word.Value) {
        if self.ShapeOf(pair) != u32(cell.InstanceInternalAccessorPair) {
            return none
        }
        bounds := BlockOf(pair)
        g := self.c.LoadValueSlot(bounds, pair, prop.AccessorPairBytes, 8)
        s := self.c.LoadValueSlot(bounds, pair, prop.AccessorPairBytes, 16)
        return some((get: g, set: s))
    }

    NativeIndex(&self, native: u32): u32 {
        return TestNativeBase +% native
    }

    InitSlot(mut self, obj: u32, rec: &trusted.ShapeRecord, slot: u32, v: word.Value): bool {
        if slot >= u32(rec.inline_cap) {
            return false
        }
        return self.SetWord(obj, rec, u32(rec.internal_words) +% slot, v)
    }

    ShapeOf(&self, obj: u32): u32 {
        return cell.ShapeId(self.c, BlockOf(obj), obj, cage.CellHeaderBytes)
    }

    WellKnownSymbolKey(&self, id: symbol.WellKnownId): u32 {
        return TestWellKnownSymIdx(id)
    }

    WellKnownSymbolValue(&self, id: symbol.WellKnownId): word.Value {
        return word.EncodeSymbolUnchecked(TestWellKnownSymIdx(id))
    }

    LoadWord(&self, obj: u32, rec: &trusted.ShapeRecord, j: u32): word.Value {
        return cell.LoadInlineSlot(self.c, BlockOf(obj), obj, CellBytes(rec), 0, j)
    }
}

/// The bounds of the cage block holding cell `idx` (each cage access is bounded to one block).
BlockOf(idx: u32): cage.NurseryBounds {
    per_block := Trunc[u32](cage.BlockSize >> 3)
    start := idx -% (idx % per_block)
    return cage.NurseryBounds(start_index: start, top_index: start +% per_block, limit_index: start +% per_block)
}

/// Writes word `j` after the header of `obj`, a cell of shape record `rec`; for NewObject, and for planting faults.
TestHeap.SetWord(&self, obj: u32, rec: &trusted.ShapeRecord, j: u32, w: word.Value): bool {
    return cell.InitInlineSlot(self.c, BlockOf(obj), obj, CellBytes(rec), 0, j, w)
}

IsGatedIntrinsic(r: &realm.Realm, id: realm.IntrinsicId): bool {
    if !r.SharedMemory() && (id == realm.IntrinsicId.SharedArrayBuffer || id == realm.IntrinsicId.SharedArrayBufferProto) {
        return true
    }
    if !r.ExperimentalStructs() && id == realm.IntrinsicId.SharedArray {
        return true
    }
    return !r.ShadowRealmEnabled() && (id == realm.IntrinsicId.ShadowRealm || id == realm.IntrinsicId.ShadowRealmProto || id == realm.IntrinsicId.WrappedFunctionCall)
}

/// True iff no active intrinsic of `r0` is an intrinsic of `r1` under any number, nor two numbers of one realm one object.
/// Only explicitly gated-off intrinsics (`SharedArrayBuffer*` when `!r.SharedMemory()`) may remain `word.Undefined`.
DisjointRealms(r0: &realm.Realm, r1: &realm.Realm): bool {
    n := table.Intrinsics.Len()
    for i in 0..n {
        id_i := table.Intrinsics[i].id
        a := r0.GetIntrinsic(id_i)
        b := r1.GetIntrinsic(id_i)
        if IsGatedIntrinsic(r0, id_i) {
            if a != word.Undefined {
                return false
            }
        } else if !word.IsObject(a) {
            return false
        }
        if IsGatedIntrinsic(r1, id_i) {
            if b != word.Undefined {
                return false
            }
        } else if !word.IsObject(b) {
            return false
        }
        for j in 0..n {
            id_j := table.Intrinsics[j].id
            b_j := r1.GetIntrinsic(id_j)
            if word.IsObject(a) && word.IsObject(b_j) && a == b_j {
                return false
            }
        }
        for j in 0..i {
            id_j := table.Intrinsics[j].id
            a_j := r0.GetIntrinsic(id_j)
            b_j := r1.GetIntrinsic(id_j)
            if (word.IsObject(a) && word.IsObject(a_j) && a == a_j) || (word.IsObject(b) && word.IsObject(b_j) && b == b_j) {
                return false
            }
        }
    }
    return true
}

/// True iff every intrinsic number the table does not make has an empty slot in `r` (a realm installs only the
/// intrinsics enabled for its build and configuration).
OnlyTableMade(r: &realm.Realm): bool {
    var k := 0
    for i in 0..realm.IntrinsicCount {
        id := realm.IntrinsicFromIndex(i) else {
            return false
        }
        if k < table.Intrinsics.Len() && table.Intrinsics[k].id == id {
            k = k + 1
        } else if r.GetIntrinsic(id) != word.Undefined {
            return false
        }
    }
    return k == table.Intrinsics.Len()
}

/// An intrinsic's cell and its shape record.
struct IntrinsicCell {
    obj: u32
    rec: trusted.ShapeRecord
}

/// The cell of intrinsic `id` of `r`.
CellOf(th: &TestHeap, ss: &shape.ShapeSpace, r: &realm.Realm, id: realm.IntrinsicId): IntrinsicCell {
    obj := word.RefIndex(r.GetIntrinsic(id))
    return IntrinsicCell(obj: obj, rec: ss.GetShape(th.ShapeOf(obj)))
}

test "L1-70 the plan: each made intrinsic's rows are its PropStart range, and the test atoms are distinct" {
    Assert(Layer() == 1 && gens.Layer() >= 2)
    // The test atoms of the table's names are distinct, so the walk's key comparisons mean what they say.
    for p in 0..table.Props.Len() {
        if pn := table.Props[p].prop.key.NameStr() {
            for q in 0..table.Globals.Len() {
                if gn := table.Globals[q].key.NameStr() {
                    Assert(pn == gn || TestAtom(pn) != TestAtom(gn))
                }
            }
            for q in 0..p {
                if qn := table.Props[q].prop.key.NameStr() {
                    Assert(qn == pn || TestAtom(qn) != TestAtom(pn))
                }
            }
        }
    }
    rows := table.Intrinsics.Len()
    // Natives holds one native per function intrinsic and per method row, as Install numbers them.
    var calls := 0
    for row in table.Intrinsics {
        calls = calls + gens.Prefix(row.form) / 2
    }
    for row in table.Props {
        calls = calls + gens.PropNativeCount(row.prop.value)
    }
    Assert(Natives.Len() == calls)
    Assert(PropStart.Len() == rows + 1 && PropStart[0] == 0 && Cast[int](PropStart[rows]) == table.Props.Len())
    for k in 0..rows {
        for p in Cast[int](PropStart[k])..Cast[int](PropStart[k + 1]) {
            Assert(table.Props[p].holder == table.Intrinsics[k].id)
        }
    }
}

test "L1-70 BI1: realms installed from the table hold its intrinsics, laid out and linked as it says, and share none" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &ss_store, MultiRealmShapes, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    var cage_tbl := vm.ReservationTable.New(&a)
    defer cage_tbl.Close()
    c := cage.Cage.Reserve(mut cage_tbl, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut cage_tbl)
    block_off := cage.NullRegionSize
    c.CommitObjectRange(&cage_tbl, block_off, TestBlocks * cage.BlockSize) else {
        Assert(false)
        return
    }
    defer {
        c.DecommitObjectRange(&cage_tbl, block_off, TestBlocks * cage.BlockSize) else {}
    }
    var th := TestHeap.New(&c, &ss, Trunc[u32](block_off >> 3), Trunc[u32](TestBlocks))
    secret := hash.Secret.New(0x0102_0304_0506_0708, 0x1112_1314_1516_1718)
    global_proto := realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)

    // Two realms of one agent, in subspaces 0 and 1, each installed by the generated Install.
    var r0 := try realm.Realm.New(&a, &ss, none, 1, 0, 1, global_proto, secret)
    defer r0.Release()
    var r1 := try realm.Realm.New(&a, &ss, none, 2, 1, 1, global_proto, secret)
    defer r1.Release()
    try Install(mut th, &ss, &types, mut r0)
    th.subspace = 1
    try Install(mut th, &ss, &types, mut r1)
    th.subspace = 0

    // Each realm's intrinsics match the table, and no object is shared, so no mutable intrinsic is. When
    // `shared_memory` is off, `SharedArrayBuffer` keeps an empty slot and is absent from `globalThis`.
    Assert(CheckInstall(mut th, &ss, &types, &r0) && CheckInstall(mut th, &ss, &types, &r1))
    Assert(DisjointRealms(&r0, &r1) && OnlyTableMade(&r0) && OnlyTableMade(&r1))
    Assert(word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.WeakMap)) && r0.GetIntrinsic(realm.IntrinsicId.SharedArrayBuffer) == word.Undefined && r0.GetIntrinsic(realm.IntrinsicId.SharedArrayBufferProto) == word.Undefined)
    sab_key := TestAtom("SharedArrayBuffer")
    Assert(r0.GetGlobalBinding(sab_key).status == exotic.GlobalReadStatus.NotDefined)
    // With shared_memory == true, SharedArrayBuffer and SharedArrayBufferProto are installed as distinct non-shared objects.
    var r_sab0 := try realm.Realm.New(&a, &ss, none, 5, 2, 1, global_proto, secret)
    defer r_sab0.Release()
    r_sab0.SetSharedMemory(true)
    th.subspace = 2
    try Install(mut th, &ss, &types, mut r_sab0)
    var r_sab1 := try realm.Realm.New(&a, &ss, none, 6, 3, 1, global_proto, secret)
    defer r_sab1.Release()
    r_sab1.SetSharedMemory(true)
    th.subspace = 3
    try Install(mut th, &ss, &types, mut r_sab1)
    th.subspace = 0
    Assert(CheckInstall(mut th, &ss, &types, &r_sab0) && CheckInstall(mut th, &ss, &types, &r_sab1))
    Assert(DisjointRealms(&r_sab0, &r_sab1) && OnlyTableMade(&r_sab0) && OnlyTableMade(&r_sab1))
    Assert(word.IsObject(r_sab0.GetIntrinsic(realm.IntrinsicId.SharedArrayBuffer)) && word.IsObject(r_sab0.GetIntrinsic(realm.IntrinsicId.SharedArrayBufferProto)))
    sab_gb := r_sab0.GetGlobalBinding(sab_key)
    Assert(sab_gb.status == exotic.GlobalReadStatus.Ok && sab_gb.val == r_sab0.GetIntrinsic(realm.IntrinsicId.SharedArrayBuffer))
    Assert(word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.Atomics)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.SuppressedError)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.DisposableStack)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.AsyncDisposableStack)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.DisposeInternal)))
    Assert(word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.Reflect)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.BigInt)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.RegExp)))
    Assert(word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.Map)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.Set)))
    Assert(word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.ArrayBuffer)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.DataView)))
    Assert(word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.TypedArrayProto)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.TypedArray)))
    Assert(word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.Int8Array)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.Uint8ClampedArray)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.Float16Array)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.BigUint64Array)))
    Assert(word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.Proxy)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.ProxyRevoke)))
    Assert(word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.Iterator)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.IteratorHelperProto)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.WrapForValidIteratorProto)))
    Assert(word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.Temporal)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.TemporalInstant)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.TemporalDuration)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.TemporalPlainTime)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.TemporalPlainDate)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.TemporalPlainDateTime)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.TemporalPlainYearMonth)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.TemporalPlainMonthDay)) && word.IsObject(r0.GetIntrinsic(realm.IntrinsicId.TemporalZonedDateTime)))

    // Error.prototype.stack is a configurable accessor pair with `"get stack"` (length 0) and `"set stack"` (length 1).
    ep := CellOf(&th, &ss, &r0, realm.IntrinsicId.ErrorProto)
    var stack_slot: u32 = 0
    for s in 0..u32(ep.rec.prop_count) {
        d := ss.DescriptorAt(th.ShapeOf(ep.obj), s).Must()
        if d.key == TestAtom("stack") {
            stack_slot = s
            Assert(d.attrs == (table.AttrAccessorBuiltin | shape.AttrAccessor))
        }
    }
    stack_pair := th.LoadWord(ep.obj, &ep.rec, u32(ep.rec.internal_words) + stack_slot)
    Assert(word.IsObject(stack_pair))
    stack_parts := th.AccessorPairParts(word.RefIndex(stack_pair)).Must()
    Assert(word.IsObject(stack_parts.get) && word.IsObject(stack_parts.set))
    get_rec := ss.GetShape(th.ShapeOf(word.RefIndex(stack_parts.get)))
    set_rec := ss.GetShape(th.ShapeOf(word.RefIndex(stack_parts.set)))
    Assert(get_rec.instance_type == cell.InstanceMethodFunction && set_rec.instance_type == cell.InstanceMethodFunction)
    Assert(th.LoadWord(word.RefIndex(stack_parts.get), &get_rec, u32(get_rec.internal_words)) == word.BoxInt32(0))
    Assert(th.LoadWord(word.RefIndex(stack_parts.get), &get_rec, u32(get_rec.internal_words) + 1) == word.EncodeString(TestAtom("get stack")).Must())
    Assert(th.LoadWord(word.RefIndex(stack_parts.set), &set_rec, u32(set_rec.internal_words)) == word.BoxInt32(1))
    Assert(th.LoadWord(word.RefIndex(stack_parts.set), &set_rec, u32(set_rec.internal_words) + 1) == word.EncodeString(TestAtom("set stack")).Must())

    // Getter-only accessors (RegExp.prototype.source, Map.prototype.size) hold `undefined` as setter.
    mp := CellOf(&th, &ss, &r0, realm.IntrinsicId.MapProto)
    var size_slot: u32 = 0
    for s in 0..u32(mp.rec.prop_count) {
        d := ss.DescriptorAt(th.ShapeOf(mp.obj), s).Must()
        if d.key == TestAtom("size") {
            size_slot = s
            Assert(d.attrs == (table.AttrAccessorBuiltin | shape.AttrAccessor))
        }
    }
    size_pair := th.LoadWord(mp.obj, &mp.rec, u32(mp.rec.internal_words) + size_slot)
    size_parts := th.AccessorPairParts(word.RefIndex(size_pair)).Must()
    Assert(word.IsObject(size_parts.get) && size_parts.set == word.Undefined)

    // Each cell has its instance type's internal words, holding the specification's initial values
    // (ECMA-262 23.1.3, 22.1.3, 21.1.3, 20.3.3; function placeholders zero-initialized).
    arr := CellOf(&th, &ss, &r0, realm.IntrinsicId.ArrayProto)
    Assert(arr.rec.internal_words == 1 && th.LoadWord(arr.obj, &arr.rec, 0) == word.BoxInt32(0))
    st := CellOf(&th, &ss, &r0, realm.IntrinsicId.StringProto)
    Assert(st.rec.internal_words == 1 && th.LoadWord(st.obj, &st.rec, 0) == word.EncodeString(TestAtom("")).Must())
    num := CellOf(&th, &ss, &r0, realm.IntrinsicId.NumberProto)
    Assert(num.rec.internal_words == 1 && th.LoadWord(num.obj, &num.rec, 0) == word.BoxInt32(0))
    bln := CellOf(&th, &ss, &r0, realm.IntrinsicId.BooleanProto)
    Assert(bln.rec.internal_words == 1 && th.LoadWord(bln.obj, &bln.rec, 0) == word.False)
    fun := CellOf(&th, &ss, &r0, realm.IntrinsicId.Object)
    Assert(fun.rec.internal_words == 3 && th.LoadWord(fun.obj, &fun.rec, 1) == 0 && th.LoadWord(fun.obj, &fun.rec, 2) == word.Undefined)
    // %Object% is the first function intrinsic, so it names native 0; its own `length` and `name` come first
    // (ECMA-262 10.3.4), configurable only, then its rows.
    Assert(th.LoadWord(fun.obj, &fun.rec, 0) == u64(TestNativeBase) && th.LoadWord(fun.obj, &fun.rec, 3) == word.BoxInt32(1))
    Assert(th.LoadWord(fun.obj, &fun.rec, 4) == word.EncodeString(TestAtom("Object")).Must())
    Assert(ss.DescriptorAt(th.ShapeOf(fun.obj), 1).Must().attrs == shape.AttrConfigurable)
    // A method row is a builtin method naming its native: Math.abs is a function of Math's own rows.
    math := CellOf(&th, &ss, &r0, realm.IntrinsicId.Math)
    var abs_slot: u32 = 0
    for s in 0..u32(math.rec.prop_count) {
        if ss.DescriptorAt(th.ShapeOf(math.obj), s).Must().key == TestAtom("abs") {
            abs_slot = s
        }
    }
    abs := th.LoadWord(math.obj, &math.rec, u32(math.rec.internal_words) + abs_slot)
    abs_rec := ss.GetShape(th.ShapeOf(word.RefIndex(abs)))
    Assert(word.IsObject(abs) && abs_rec.instance_type == cell.InstanceMethodFunction)
    Assert(th.LoadWord(word.RefIndex(abs), &abs_rec, 0) >= u64(TestNativeBase) && th.LoadWord(word.RefIndex(abs), &abs_rec, 0) < u64(TestNativeBase) + Cast[u64](Natives.Len()))
    for row in table.Intrinsics {
        if !IsGatedIntrinsic(&r0, row.id) {
            cl := CellOf(&th, &ss, &r0, row.id)
            Assert(cl.rec.internal_words == types.Get(cl.rec.instance_type).fixed_internal_words)
        }
        if !IsGatedIntrinsic(&r_sab0, row.id) {
            cl_sab := CellOf(&th, &ss, &r_sab0, row.id)
            Assert(cl_sab.rec.internal_words == types.Get(cl_sab.rec.instance_type).fixed_internal_words)
        }
    }
    // ECMA-262 22.1.3: String.prototype's own `length` is +0, fixed as a shape property.
    Assert(th.LoadWord(st.obj, &st.rec, 1) == word.BoxInt32(0) && ss.DescriptorAt(th.ShapeOf(st.obj), 0).Must().attrs == table.AttrFixed)

    // The global properties' attributes hold (ECMA-262 19.1, 19.3): NaN is read-only, Object writable.
    nan_write := try r0.SetGlobalBinding(TestAtom("NaN"), word.BoxInt32(1), 0, false, 1)
    Assert(nan_write.status == exotic.GlobalWriteStatus.ReadOnlyTypeError)
    obj_write := try r0.SetGlobalBinding(TestAtom("Object"), word.BoxInt32(2), 0, false, 1)
    Assert(obj_write.status == exotic.GlobalWriteStatus.Ok && r0.GetGlobalBinding(TestAtom("Object")).val == word.BoxInt32(2))
    Assert(!CheckInstall(mut th, &ss, &types, &r0))
    restore := try r0.SetGlobalBinding(TestAtom("Object"), r0.GetIntrinsic(realm.IntrinsicId.Object), 0, false, 2)
    Assert(restore.status == exotic.GlobalWriteStatus.Ok && CheckInstall(mut th, &ss, &types, &r0))

    // Links resolve in their own realm: Object.prototype.constructor is r0's Object, never r1's.
    op := CellOf(&th, &ss, &r0, realm.IntrinsicId.ObjectProto)
    Assert(th.LoadWord(op.obj, &op.rec, 0) == r0.GetIntrinsic(realm.IntrinsicId.Object))
    Assert(r0.GetIntrinsic(realm.IntrinsicId.Object) != r1.GetIntrinsic(realm.IntrinsicId.Object))
    // A third install of an existing subspace makes new objects at the same shapes (shapes shared, objects not).
    var r2 := try realm.Realm.New(&a, &ss, none, 3, 0, 2, global_proto, secret)
    defer r2.Release()
    try Install(mut th, &ss, &types, mut r2)
    Assert(CheckInstall(mut th, &ss, &types, &r2) && DisjointRealms(&r0, &r2))
    Assert(th.ShapeOf(CellOf(&th, &ss, &r2, realm.IntrinsicId.ObjectProto).obj) == th.ShapeOf(op.obj))

    // The walk fails on each planted fault: a missing intrinsic; an empty prototype (%Iterator.prototype%)
    // and an empty link target (%String.prototype.trimStart%, reached by trimStart and
    // trimLeft); a row's wrong value; a wrong internal word; and a shared intrinsic.
    for id in [realm.IntrinsicId.Math, realm.IntrinsicId.IteratorProto, realm.IntrinsicId.StringProtoTrimStart] {
        saved := r1.GetIntrinsic(id)
        Assert(r1.SetIntrinsic(id, word.Undefined))
        Assert(!CheckInstall(mut th, &ss, &types, &r1))
        Assert(r1.SetIntrinsic(id, saved))
        Assert(CheckInstall(mut th, &ss, &types, &r1))
    }
    Assert(th.InitSlot(op.obj, &op.rec, 0, word.Null))
    Assert(!CheckInstall(mut th, &ss, &types, &r0))
    Assert(th.InitSlot(op.obj, &op.rec, 0, r0.GetIntrinsic(realm.IntrinsicId.Object)))
    Assert(CheckInstall(mut th, &ss, &types, &r0))
    Assert(th.SetWord(bln.obj, &bln.rec, 0, word.True))
    Assert(!CheckInstall(mut th, &ss, &types, &r0))
    Assert(th.SetWord(bln.obj, &bln.rec, 0, word.False) && CheckInstall(mut th, &ss, &types, &r0))
    // The method and accessor clauses: a method slot holding another method (natives are counted in order), a function
    // intrinsic whose function index is not its native's, and a tampered accessor pair.
    abs_at := u32(math.rec.internal_words) + abs_slot
    other := th.LoadWord(math.obj, &math.rec, abs_at + 1)
    Assert(th.SetWord(math.obj, &math.rec, abs_at, other) && !CheckInstall(mut th, &ss, &types, &r0))
    Assert(th.SetWord(math.obj, &math.rec, abs_at, abs) && CheckInstall(mut th, &ss, &types, &r0))
    stack_at := u32(ep.rec.internal_words) + stack_slot
    bad_pair := th.NewAccessorPair(stack_parts.get, word.Undefined).Must()
    Assert(th.SetWord(ep.obj, &ep.rec, stack_at, bad_pair) && !CheckInstall(mut th, &ss, &types, &r0))
    Assert(th.SetWord(ep.obj, &ep.rec, stack_at, stack_pair) && CheckInstall(mut th, &ss, &types, &r0))
    Assert(th.SetWord(ep.obj, &ep.rec, stack_at, abs) && !CheckInstall(mut th, &ss, &types, &r0))
    Assert(th.SetWord(ep.obj, &ep.rec, stack_at, stack_pair) && CheckInstall(mut th, &ss, &types, &r0))
    Assert(th.SetWord(fun.obj, &fun.rec, 0, u64(TestNativeBase) + 999) && !CheckInstall(mut th, &ss, &types, &r0))
    Assert(th.SetWord(fun.obj, &fun.rec, 0, u64(TestNativeBase)) && CheckInstall(mut th, &ss, &types, &r0))
    Assert(r1.SetIntrinsic(realm.IntrinsicId.Error, r0.GetIntrinsic(realm.IntrinsicId.Error)))
    Assert(!DisjointRealms(&r0, &r1))
}

test "L1-70 an install that runs out of heap, or is given a wrong plan, fails cleanly" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    var cage_tbl := vm.ReservationTable.New(&a)
    defer cage_tbl.Close()
    c := cage.Cage.Reserve(mut cage_tbl, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut cage_tbl)
    block_off := cage.NullRegionSize
    c.CommitObjectRange(&cage_tbl, block_off, cage.BlockSize) else {
        Assert(false)
        return
    }
    defer {
        c.DecommitObjectRange(&cage_tbl, block_off, cage.BlockSize) else {}
    }
    secret := hash.Secret.New(1, 2)
    var r := try realm.Realm.New(&a, &ss, none, 1, 0, 1, realm.ProtoNull, secret)
    defer r.Release()
    // A plan that is not the table's fails with RangeError before any cell is made, and the walk refuses it.
    var th := TestHeap.New(&c, &ss, Trunc[u32](block_off >> 3), 1)
    start := th.next
    var refused := false
    gens.Installer.Run(mut th, &ss, &types, mut r, PropStart[..PropStart.Len() - 1]) else err {
        match err {
            vm.RangeError {
                refused = true
            }
            _ {}
        }
    }
    Assert(refused && th.next == start && !gens.Installer.Check(mut th, &ss, &types, &r, PropStart[1..]))
    // A heap with room for four granules: the second intrinsic does not fit, and the install fails with OutOfMemory.
    th.limit = th.next +% 4
    Install(mut th, &ss, &types, mut r) else err {
        match err {
            OutOfMemory {}
            _ { Assert(false) }
        }
        return
    }
    Assert(false)
}

test "L8-26: ShadowRealm global and intrinsics are completely absent when proposal flag is off and present when enabled" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    var cage_tbl := vm.ReservationTable.New(&a)
    defer cage_tbl.Close()
    c := cage.Cage.Reserve(mut cage_tbl, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut cage_tbl)
    block_off := cage.NullRegionSize
    c.CommitObjectRange(&cage_tbl, block_off, cage.BlockSize * TestBlocks) else {
        Assert(false)
        return
    }
    defer {
        c.DecommitObjectRange(&cage_tbl, block_off, cage.BlockSize * TestBlocks) else {}
    }
    secret := hash.Secret.New(1, 2)

    // Flag off (default): ShadowRealm absent from globals and intrinsics.
    var r_off := try realm.Realm.New(&a, &ss, none, 1, 0, 1, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret)
    defer r_off.Release()
    Assert(!r_off.ShadowRealmEnabled())
    var th0 := TestHeap.New(&c, &ss, Trunc[u32](block_off >> 3), 4)
    try Install(mut th0, &ss, &types, mut r_off)
    Assert(r_off.GetIntrinsic(realm.IntrinsicId.ShadowRealm) == word.Undefined)
    Assert(r_off.GetIntrinsic(realm.IntrinsicId.ShadowRealmProto) == word.Undefined)
    Assert(r_off.GetIntrinsic(realm.IntrinsicId.WrappedFunctionCall) == word.Undefined)
    Assert(r_off.GetGlobalBinding(TestAtom("ShadowRealm")).status == exotic.GlobalReadStatus.NotDefined)
    Assert(CheckInstall(mut th0, &ss, &types, &r_off))

    // Flag on: ShadowRealm global, prototype, and WrappedFunctionCall installed and verified.
    var r_on := try realm.Realm.New(&a, &ss, none, 2, 0, 1, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret)
    defer r_on.Release()
    r_on.SetProposalsMask(realm.ProposalShadowRealm)
    Assert(r_on.ShadowRealmEnabled())
    var th1 := TestHeap.New(&c, &ss, Trunc[u32]((block_off +% (cage.BlockSize *% 4)) >> 3), 4)
    try Install(mut th1, &ss, &types, mut r_on)
    Assert(word.IsObject(r_on.GetIntrinsic(realm.IntrinsicId.ShadowRealm)))
    Assert(word.IsObject(r_on.GetIntrinsic(realm.IntrinsicId.ShadowRealmProto)))
    Assert(word.IsObject(r_on.GetIntrinsic(realm.IntrinsicId.WrappedFunctionCall)))
    gb := r_on.GetGlobalBinding(TestAtom("ShadowRealm"))
    Assert(gb.status == exotic.GlobalReadStatus.Ok && gb.val == r_on.GetIntrinsic(realm.IntrinsicId.ShadowRealm))
    Assert(CheckInstall(mut th1, &ss, &types, &r_on))
    Assert(r_on.InstallFn().IsSome())
}

test "L6-28: SharedArray global and intrinsic are completely absent when experimental_structs is off and present when enabled" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    var cage_tbl := vm.ReservationTable.New(&a)
    defer cage_tbl.Close()
    c := cage.Cage.Reserve(mut cage_tbl, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut cage_tbl)
    block_off := cage.NullRegionSize
    c.CommitObjectRange(&cage_tbl, block_off, cage.BlockSize * TestBlocks) else {
        Assert(false)
        return
    }
    defer {
        c.DecommitObjectRange(&cage_tbl, block_off, cage.BlockSize * TestBlocks) else {}
    }
    secret := hash.Secret.New(3, 4)

    // Flag off (default): SharedArray absent from globals and intrinsics.
    var r_off := try realm.Realm.New(&a, &ss, none, 1, 0, 1, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret)
    defer r_off.Release()
    Assert(!r_off.ExperimentalStructs())
    var th0 := TestHeap.New(&c, &ss, Trunc[u32](block_off >> 3), 4)
    try Install(mut th0, &ss, &types, mut r_off)
    Assert(r_off.GetIntrinsic(realm.IntrinsicId.SharedArray) == word.Undefined)
    Assert(r_off.GetGlobalBinding(TestAtom("SharedArray")).status == exotic.GlobalReadStatus.NotDefined)
    Assert(CheckInstall(mut th0, &ss, &types, &r_off))

    // Flag on: SharedArray global and constructor intrinsic installed and verified.
    var r_on := try realm.Realm.New(&a, &ss, none, 2, 0, 1, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret)
    defer r_on.Release()
    r_on.SetExperimentalStructs(true)
    Assert(r_on.ExperimentalStructs())
    var th1 := TestHeap.New(&c, &ss, Trunc[u32]((block_off +% (cage.BlockSize *% 4)) >> 3), 4)
    try Install(mut th1, &ss, &types, mut r_on)
    Assert(word.IsObject(r_on.GetIntrinsic(realm.IntrinsicId.SharedArray)))
    gb := r_on.GetGlobalBinding(TestAtom("SharedArray"))
    Assert(gb.status == exotic.GlobalReadStatus.Ok && gb.val == r_on.GetIntrinsic(realm.IntrinsicId.SharedArray))
    Assert(CheckInstall(mut th1, &ss, &types, &r_on))

    // Secondary realm keeps SharedArray gated by Realm.ExperimentalStructs() too.
    rid_off2 := try r_off.CreateSecondaryRealm(&ss, none, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret)
    _ = r_off.SwitchActiveRealm(rid_off2).Must()
    var th_sec := TestHeap.New(&c, &ss, Trunc[u32]((block_off +% (cage.BlockSize *% 8)) >> 3), 4)
    th_sec.subspace = r_off.Subspace()
    try Install(mut th_sec, &ss, &types, mut r_off)
    Assert(r_off.GetIntrinsic(realm.IntrinsicId.SharedArray) == word.Undefined)
    Assert(r_off.GetGlobalBinding(TestAtom("SharedArray")).status == exotic.GlobalReadStatus.NotDefined)
    Assert(CheckInstall(mut th_sec, &ss, &types, &r_off))
    _ = r_off.SwitchActiveRealm(1).Must()
}
