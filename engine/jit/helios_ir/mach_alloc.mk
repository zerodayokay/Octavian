// Why: register allocators need a uniform post-allocation interface to hand operand
// locations, live ranges, sequenced moves, stack maps, and exit recipes to emitters.
// What: MachRange, MachMove, MachMapSlot, MachExit, MachAllocBuild, and MachAlloc.
// How: an allocator appends records in any order to MachAllocBuild; Finish sorts and
// indexes them into dense arena slices on MachAlloc for O(1) emitter and verifier queries.
//
// Points and moves. Instruction i owns points 2i (before: early uses/defs and before
// moves) and 2i + 1 (after: late uses/defs, clobbers, and after moves). Edge moves run
// on non-critical edges after the source terminator and before the target block's entry.

import layout

/// No index: an instruction with no stack map or exit.
export const NoMachIndex: u32 = 0xFFFF_FFFF

/// One live range of a vreg: it is in `loc` at every point of `[from, to)`.
export struct MachRange {
    /// The vreg.
    export vreg: Vreg
    /// The first point.
    export from: MachPoint
    /// The point past the last.
    export to: MachPoint
    /// Where it is.
    export loc: Location
}

/// One move: copy `src` to `dst` (a register, a slot, or from a constant), `rep` saying how wide and in which file.
export struct MachMove {
    /// The source (`Const` for a rematerialized constant).
    export src: Location
    /// The destination (a register or a slot).
    export dst: Location
    /// The moved value's representation (a `Vec` moves its whole register).
    export rep: Rep
}

/// One stack-map entry: a slot holding a reference, and whether it holds a bare `u32` cage index (an
/// `Index32` value) rather than a tagged word.
export struct MachMapSlot {
    /// The slot's offset from `rbp` in 8-byte units.
    export slot: i32
    /// True for a cage index, false for a tagged word.
    export index: bool
}

/// One exit's recipes: `nframes` frames, outermost first, each with one recipe per value of its frame state
/// (`FsRegs` header recipes, then one per register after `this`; `Undefined` for a dead register).
export struct MachExit {
    /// The exiting instruction.
    export inst: u32
    /// Its frame state (the innermost frame's).
    export state: FrameStateId
    /// The frame count.
    export nframes: u32
    /// The first recipe's index in the recipe list.
    export recipes_at: u32
    /// The recipe count over all frames.
    export nrecipes: u32
}

// A tagged entry of the build lists: a move at a point, a move on an edge, a stack map, or an exit.
struct MachKeyed {
    key: u32
    at: u32
    n: u32
}

/// An allocation being built, in a compile's arena.
export view struct MachAllocBuild {
    ninsts: int
    nedges: int
    nvregs: int
    op_locs: mut []Location
    ranges: List[MachRange]
    moves: List[MachMove]
    move_keys: List[MachPoint]
    edge_moves: List[MachMove]
    edge_keys: List[u32]
    maps: List[MachKeyed]
    map_slots: List[MachMapSlot]
    exits: List[MachExit]
    recipes: List[Recipe]
    objs: List[RematObj]
    frame_slots: u32
}

/// An empty allocation of `f` (finished), in `a`: every operand's location is none. Allocates one operand-sized
/// array.
export MachAllocBuild.New(a: &Arena, f: &MachFunc): layout.CompileError!MachAllocBuild from a {
    if !f.IsFinished() {
        fail MachBad()
    }
    var op_locs := a.Slice[Location](f.OperandCount()) else { fail MachOom() }
    for i in 0..op_locs.Len() {
        op_locs[i] = Location.None()
    }
    return MachAllocBuild(
        ninsts: f.InstCount(),
        nedges: f.EdgeCount(),
        nvregs: f.VregCount(),
        op_locs: op_locs,
        ranges: List[MachRange].New(a),
        moves: List[MachMove].New(a),
        move_keys: List[MachPoint].New(a),
        edge_moves: List[MachMove].New(a),
        edge_keys: List[u32].New(a),
        maps: List[MachKeyed].New(a),
        map_slots: List[MachMapSlot].New(a),
        exits: List[MachExit].New(a),
        recipes: List[Recipe].New(a),
        objs: List[RematObj].New(a),
        frame_slots: 0,
    )
}

/// Sets the location of operand `k` of instruction `i` of `f`.
export MachAllocBuild.SetOperandLoc(mut self, f: &MachFunc, i: u32, k: int, loc: Location): layout.CompileError!void {
    if int(i) >= f.InstCount() || k < 0 || k >= int(f.InstAt(i).nops) {
        fail MachBad()
    }
    self.op_locs[int(f.InstAt(i).ops_at) + k] = loc
}

/// Records that `v` is in `loc` over `[from, to)`. A vreg's ranges must be added in increasing, disjoint order.
export MachAllocBuild.AddRange(mut self, v: Vreg, from: MachPoint, to: MachPoint, loc: Location): layout.CompileError!void {
    if int(v) >= self.nvregs || from >= to || int(to) > self.ninsts * 2 + 2 {
        fail MachBad()
    }
    self.ranges.Push(MachRange(vreg: v, from: from, to: to, loc: loc)) else { fail MachOom() }
}

/// Appends a move at point `p` (after the moves already there).
export MachAllocBuild.AddMove(mut self, p: MachPoint, m: MachMove): layout.CompileError!void {
    if int(p) >= self.ninsts * 2 {
        fail MachBad()
    }
    self.moves.Push(m) else { fail MachOom() }
    self.move_keys.Push(p) else { fail MachOom() }
}

/// Appends a move on edge `e` (after the moves already there).
export MachAllocBuild.AddEdgeMove(mut self, e: u32, m: MachMove): layout.CompileError!void {
    if int(e) >= self.nedges {
        fail MachBad()
    }
    self.edge_moves.Push(m) else { fail MachOom() }
    self.edge_keys.Push(e) else { fail MachOom() }
}

/// Records the stack map of safepoint instruction `i`: the slots holding references live across it. One per
/// instruction.
export MachAllocBuild.AddStackMap(mut self, i: u32, slots: []MachMapSlot): layout.CompileError!void {
    if int(i) >= self.ninsts {
        fail MachBad()
    }
    at := Trunc[u32](self.map_slots.Len())
    for s in slots {
        self.map_slots.Push(s) else { fail MachOom() }
    }
    self.maps.Push(MachKeyed(key: i, at: at, n: Trunc[u32](slots.Len()))) else { fail MachOom() }
}

// Appends `rs` to the recipe list, refusing any ill-formed recipe (`Recipe.IsWellFormed`).
MachAllocBuild.PushRecipes(mut self, rs: []Recipe): layout.CompileError!void {
    for r in rs {
        if !r.IsWellFormed() {
            fail MachBad()
        }
        self.recipes.Push(r) else { fail MachOom() }
    }
}

/// Adds a `Remat` object of shape `shape` with field recipes `field_recipes` to the object table and returns its id (the
/// operand of `Recipe.RematOf`). Objects may name each other, so add them all before the exits that use them. Fails on
/// an ill-formed recipe (`Recipe.IsWellFormed`).
export MachAllocBuild.AddRematObj(mut self, shape: u32, field_recipes: []Recipe): layout.CompileError!u32 {
    id := Trunc[u32](self.objs.Len())
    at := Trunc[u32](self.recipes.Len())
    try self.PushRecipes(field_recipes)
    self.objs.Push(RematObj(shape: shape, fields_at: at, nfields: Trunc[u32](field_recipes.Len()))) else { fail MachOom() }
    return id
}

/// Records exit instruction `i`'s recipes: `nframes` frames of frame state `fs`'s chain, outermost first, their
/// recipes concatenated in `recipes`. One per instruction. Fails on an ill-formed recipe (`Recipe.IsWellFormed`).
export MachAllocBuild.AddExit(mut self, i: u32, fs: FrameStateId, nframes: u32, recipes: []Recipe): layout.CompileError!void {
    if int(i) >= self.ninsts || nframes == 0 {
        fail MachBad()
    }
    at := Trunc[u32](self.recipes.Len())
    try self.PushRecipes(recipes)
    x := MachExit(inst: i, state: fs, nframes: nframes, recipes_at: at, nrecipes: Trunc[u32](recipes.Len()))
    self.exits.Push(x) else { fail MachOom() }
}

/// Sets the number of 8-byte spill slots the frame needs below the fixed slots (slots `SlotFirstSpill` down to
/// `SlotFirstSpill - n + 1`).
export MachAllocBuild.SetFrameSlots(mut self, n: u32) {
    self.frame_slots = n
}

// A stable counting sort of `keys` (each below `nkeys`) giving the start index of each key's run (nkeys + 1 entries)
// and the permutation that sorts them.
MachCountSort(a: &Arena, keys: []u32, nkeys: int): layout.CompileError!MachSorted from a {
    var at := a.Slice[u32](nkeys + 1) else { fail MachOom() }
    for k in keys {
        at[int(k) + 1] += 1
    }
    for i in 0..nkeys {
        at[i + 1] += at[i]
    }
    var fill := a.Slice[u32](nkeys) else { fail MachOom() }
    for i in 0..nkeys {
        fill[i] = at[i]
    }
    var perm := a.Slice[u32](keys.Len()) else { fail MachOom() }
    for i, k in keys {
        perm[int(fill[int(k)])] = Trunc[u32](i)
        fill[int(k)] += 1
    }
    return MachSorted(at: at, perm: perm)
}

// The result of MachCountSort.
view struct MachSorted {
    at: mut []u32
    perm: mut []u32
}

/// Indexes the build into a finished allocation, in `a`. Fails when a vreg's ranges overlap or are out of order, an
/// instruction has two stack maps or two exits, or a `Remat` recipe names no object. The result is in `a` alone, so
/// it outlives the build. O(operands + ranges + moves + instructions + recipes).
export MachAllocBuild.Finish(&self, a: &Arena): layout.CompileError!MachAlloc from a {
    for r in self.recipes.Items() {
        if r.tag == RecipeTag.Remat && int(r.at) >= self.objs.Len() {
            fail MachBad()
        }
    }
    // Ranges by vreg, keeping each vreg's order.
    var rkeys := a.Slice[u32](self.ranges.Len()) else { fail MachOom() }
    for i, r in self.ranges.Items() {
        rkeys[i] = r.vreg
    }
    rs := try MachCountSort(a, rkeys[..], self.nvregs)
    var ranges := a.Slice[MachRange](self.ranges.Len()) else { fail MachOom() }
    for i, p in rs.perm {
        ranges[i] = self.ranges[int(p)]
        if i > 0 && ranges[i - 1].vreg == ranges[i].vreg && ranges[i - 1].to > ranges[i].from {
            fail MachBad()
        }
    }
    ms := try MachCountSort(a, self.move_keys.Items(), self.ninsts * 2)
    var moves := a.Slice[MachMove](self.moves.Len()) else { fail MachOom() }
    for i, p in ms.perm {
        moves[i] = self.moves[int(p)]
    }
    es := try MachCountSort(a, self.edge_keys.Items(), self.nedges)
    var edge_moves := a.Slice[MachMove](self.edge_moves.Len()) else { fail MachOom() }
    for i, p in es.perm {
        edge_moves[i] = self.edge_moves[int(p)]
    }
    var map_of := a.Slice[u32](self.ninsts) else { fail MachOom() }
    var exit_of := a.Slice[u32](self.ninsts) else { fail MachOom() }
    for i in 0..self.ninsts {
        map_of[i] = NoMachIndex
        exit_of[i] = NoMachIndex
    }
    for k, m in self.maps.Items() {
        if map_of[int(m.key)] != NoMachIndex {
            fail MachBad()
        }
        map_of[int(m.key)] = Trunc[u32](k)
    }
    for k, x in self.exits.Items() {
        if exit_of[int(x.inst)] != NoMachIndex {
            fail MachBad()
        }
        exit_of[int(x.inst)] = Trunc[u32](k)
    }
    // The result owns arena copies of the build's lists.
    var op_locs := a.Slice[Location](self.op_locs.Len()) else { fail MachOom() }
    for i, x in self.op_locs {
        op_locs[i] = x
    }
    var maps := a.Slice[MachKeyed](self.maps.Len()) else { fail MachOom() }
    for i, x in self.maps.Items() {
        maps[i] = x
    }
    var map_slots := a.Slice[MachMapSlot](self.map_slots.Len()) else { fail MachOom() }
    for i, x in self.map_slots.Items() {
        map_slots[i] = x
    }
    var exits := a.Slice[MachExit](self.exits.Len()) else { fail MachOom() }
    for i, x in self.exits.Items() {
        exits[i] = x
    }
    var recipes := a.Slice[Recipe](self.recipes.Len()) else { fail MachOom() }
    for i, x in self.recipes.Items() {
        recipes[i] = x
    }
    var objs := a.Slice[RematObj](self.objs.Len()) else { fail MachOom() }
    for i, x in self.objs.Items() {
        objs[i] = x
    }
    return MachAlloc(
        op_locs: op_locs[..],
        vreg_at: rs.at[..],
        ranges: ranges[..],
        point_at: ms.at[..],
        moves: moves[..],
        edge_at: es.at[..],
        edge_moves: edge_moves[..],
        map_of: map_of[..],
        maps: maps[..],
        map_slots: map_slots[..],
        exit_of: exit_of[..],
        exits: exits[..],
        recipes: recipes[..],
        objs: objs[..],
        frame_slots: self.frame_slots,
    )
}

/// A finished allocation of one `MachFunc` (see the file comment). Read-only.
export view struct MachAlloc {
    op_locs: []Location
    vreg_at: []u32
    ranges: []MachRange
    point_at: []u32
    moves: []MachMove
    edge_at: []u32
    edge_moves: []MachMove
    map_of: []u32
    maps: []MachKeyed
    map_slots: []MachMapSlot
    exit_of: []u32
    exits: []MachExit
    recipes: []Recipe
    objs: []RematObj
    frame_slots: u32
}

/// Whether the allocation's index tables have the dimensions of `f`. This only proves their bounds, not
/// that the allocation belongs to `f`.
export MachAlloc.MatchesDimensions(&self, f: &MachFunc): bool {
    return self.op_locs.Len() == f.OperandCount() && self.vreg_at.Len() == f.VregCount() + 1 &&
        self.point_at.Len() == f.InstCount() * 2 + 1 && self.edge_at.Len() == f.EdgeCount() + 1 &&
        self.map_of.Len() == f.InstCount()
}

/// The location of operand `k` of instruction `i` of `f`.
export MachAlloc.OperandLoc(&self, f: &MachFunc, i: u32, k: int): Location {
    return self.op_locs[int(f.InstAt(i).ops_at) + k]
}

/// The ranges of `v`, in increasing order.
export MachAlloc.RangesOf(&self, v: Vreg): []MachRange from self {
    return self.ranges[int(self.vreg_at[int(v)])..int(self.vreg_at[int(v) + 1])]
}

/// Where `v` is at point `p`, or `Location.None()` when no range of it covers `p`. O(log ranges of v).
export MachAlloc.LocationAt(&self, v: Vreg, p: MachPoint): Location {
    rs := self.RangesOf(v)
    var lo := 0
    var hi := rs.Len()
    for lo < hi {
        mid := (lo + hi) / 2
        if rs[mid].to <= p {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    if lo < rs.Len() && rs[lo].from <= p {
        return rs[lo].loc
    }
    return Location.None()
}

/// The sequenced moves at point `p`.
export MachAlloc.MovesAt(&self, p: MachPoint): []MachMove from self {
    return self.moves[int(self.point_at[int(p)])..int(self.point_at[int(p) + 1])]
}

/// The sequenced moves on edge `e`.
export MachAlloc.EdgeMoves(&self, e: u32): []MachMove from self {
    return self.edge_moves[int(self.edge_at[int(e)])..int(self.edge_at[int(e) + 1])]
}

/// True when instruction `i` has a stack map.
export MachAlloc.HasStackMap(&self, i: u32): bool {
    return self.map_of[int(i)] != NoMachIndex
}

/// The stack map of instruction `i` (empty when it has none).
export MachAlloc.StackMap(&self, i: u32): []MachMapSlot from self {
    k := self.map_of[int(i)]
    if k == NoMachIndex {
        return self.map_slots[0..0]
    }
    m := self.maps[int(k)]
    return self.map_slots[int(m.at)..int(m.at + m.n)]
}

/// The number of exits.
export MachAlloc.ExitCount(&self): int {
    return self.exits.Len()
}

/// Exit `x` (`0..ExitCount()`, in the order they were added).
export MachAlloc.ExitAt(&self, x: int): MachExit {
    return self.exits[x]
}

/// The exit of instruction `i`, or none.
export MachAlloc.ExitOf(&self, i: u32): ?MachExit {
    k := self.exit_of[int(i)]
    if k == NoMachIndex {
        return none
    }
    return some(self.exits[int(k)])
}

/// The recipes of exit `x`, all frames, outermost first.
export MachAlloc.ExitRecipes(&self, x: MachExit): []Recipe from self {
    return self.recipes[int(x.recipes_at)..int(x.recipes_at + x.nrecipes)]
}

/// The number of `Remat` objects.
export MachAlloc.RematCount(&self): int {
    return self.objs.Len()
}

/// `Remat` object `id`.
export MachAlloc.RematAt(&self, id: u32): RematObj {
    return self.objs[int(id)]
}

/// The field recipes of `Remat` object `o`.
export MachAlloc.RematFields(&self, o: RematObj): []Recipe from self {
    return self.recipes[int(o.fields_at)..int(o.fields_at + o.nfields)]
}

/// The frame's spill-slot count.
export MachAlloc.FrameSlots(&self): u32 {
    return self.frame_slots
}
