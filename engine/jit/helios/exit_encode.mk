// Why: Encodes post-allocation machine exit descriptors into the compact `exits` byte stream with content deduplication and delta compression.
// What: `ExitEncoding` (`Bytes`, `Count`, `DescriptorOf`) and `ExitEncode`.
// How: Walks frame-state chains and `Remat` object graphs once per exit, deduplicates identical byte encodings via hash table so identical exits share snippets, and emits delta descriptors against the latest matching-shape base unless savings fall below one third.

import helios_ir
import layout
import verify_rel

/// The encoded `exits` stream of one machine function, and each exiting instruction's descriptor index.
export view struct ExitEncoding {
    bytes: []u8
    desc_of: []u32
    count: int
}

/// The stream's bytes (exit_format.mk; read them with `ExitTable.Open`).
export ExitEncoding.Bytes(&self): []u8 from self {
    return self.bytes
}

/// The number of distinct descriptors.
export ExitEncoding.Count(&self): int {
    return self.count
}

/// The descriptor index of instruction `i` (its snippet key), or `helios_ir.NoMachIndex` when `i` does not exit.
export ExitEncoding.DescriptorOf(&self, i: u32): u32 {
    if int(i) >= self.desc_of.Len() {
        return helios_ir.NoMachIndex
    }
    return self.desc_of[int(i)]
}

// The error every failed allocation becomes.
ExitOom(): layout.CompileError {
    return layout.CompileError(kind: layout.CompileErrorKind.Limit)
}

// The error of an allocation result that disagrees with its graph (an internal invariant of the allocator).
ExitBad(): layout.CompileError {
    return layout.CompileError.Internal()
}

// What one exit is, apart from its recipes.
struct ExitHead {
    kind: u8
    site: helios_ir.Site
    has_result: bool
    result: helios_ir.Recipe
}

// One frame shape a full descriptor was written for: its frames' value counts are `regs[at..at + nframes]`.
struct ExitShape {
    hash: u32
    at: u32
    nframes: u32
    // The allocation exit and the descriptor index of the latest full descriptor of this shape.
    exit: int
    desc: u32
}

// The encoder's state, in the compile's arena. `full` and `delta` are scratch runs at least as long as the largest
// descriptor yet (they only grow); the current exit's forms are their first `full_len` and `delta_len` bytes.
view struct ExitEncoder {
    full: List[u8]
    full_len: int
    delta: List[u8]
    delta_len: int
    body: List[u8]
    starts: List[u32]
    archive: List[u8]
    arch_at: List[u32]
    hashes: List[u32]
    table: List[u32]
    shapes: List[ExitShape]
    shape_regs: List[u32]
    chain: List[helios_ir.FrameStateId]
    obj_ids: mut []u32
    obj_mark: mut []u32
    objs: List[u32]
    // The field count over `objs`.
    nfields: u32
    stack: List[u32]
    stamp: u32
}

/// Encodes every exit of `alloc` (an allocation of `f`, whose exits name frame states of `g`) into an `exits`
/// stream, in `a`. Fails with `CompileError.Internal` when an exit's recipes do not match its frame states.
/// O(recipes + objects + exits x frames), one pass over the exits.
export ExitEncode(g: &helios_ir.Graph, f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, a: &Arena): layout.CompileError!ExitEncoding from a {
    var desc_of := a.Slice[u32](f.InstCount()) else { fail ExitOom() }
    desc_of.Fill(helios_ir.NoMachIndex)
    var e := try ExitEncoder.New(a, alloc.RematCount())
    for xi in 0..alloc.ExitCount() {
        x := alloc.ExitAt(xi)
        if int(x.inst) >= f.InstCount() {
            fail ExitBad()
        }
        desc_of[int(x.inst)] = try e.One(g, f, alloc, xi)
    }
    bytes := try e.Assemble(a)
    return ExitEncoding(bytes: bytes, desc_of: desc_of[..], count: e.starts.Len())
}

// An empty encoder for a function with `nremat` `Remat` objects.
ExitEncoder.New(a: &Arena, nremat: int): layout.CompileError!ExitEncoder from a {
    var obj_ids := a.Slice[u32](nremat) else { fail ExitOom() }
    var obj_mark := a.Slice[u32](nremat) else { fail ExitOom() }
    obj_mark.Fill(0)
    return ExitEncoder(
        full: List[u8].New(a),
        full_len: 0,
        delta: List[u8].New(a),
        delta_len: 0,
        body: List[u8].New(a),
        starts: List[u32].New(a),
        archive: List[u8].New(a),
        arch_at: List[u32].New(a),
        hashes: List[u32].New(a),
        table: List[u32].New(a),
        shapes: List[ExitShape].New(a),
        shape_regs: List[u32].New(a),
        chain: List[helios_ir.FrameStateId].New(a),
        obj_ids: obj_ids,
        obj_mark: obj_mark,
        objs: List[u32].New(a),
        nfields: 0,
        stack: List[u32].New(a),
        stamp: 0,
    )
}

// Encodes allocation exit `xi` and returns its descriptor index: an equal earlier one's, or a new one's.
ExitEncoder.One(mut self, g: &helios_ir.Graph, f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, xi: int): layout.CompileError!u32 {
    x := alloc.ExitAt(xi)
    head := try ExitHeadOf(g, f, alloc, x)
    try self.Chain(g, x)
    recipes := alloc.ExitRecipes(x)
    try self.CollectObjects(g, f, alloc, recipes, &head, verify_rel.ExitJ27VecRegs(f, alloc, x.inst))
    self.EncodeFull(g, alloc, &head, recipes) else { fail ExitOom() }
    h := ExitHash(self.full.Items()[0..self.full_len])
    if d := self.Find(h) {
        return d
    }
    d := Trunc[u32](self.starts.Len())
    self.Archive(h, d) else { fail ExitOom() }
    self.starts.Push(Trunc[u32](self.body.Len())) else { fail ExitOom() }
    var use_delta := false
    if self.objs.Len() == 0 {
        sh := self.ShapeHash(g)
        if base := self.FindShape(g, sh) {
            bs := self.shapes[base]
            self.EncodeDelta(g, &head, recipes, alloc.ExitRecipes(alloc.ExitAt(bs.exit)), bs.desc) else { fail ExitOom() }
            // A delta that saves less than a third of the full form says the base has drifted from this point of
            // the function: this exit is written full and becomes its shape's base, nearer the exits after it
            // (provisional: 12% smaller on tests_exit_bench.mk's function than rebasing only when a delta is no
            // shorter).
            if self.delta_len * 3 <= self.full_len * 2 {
                use_delta = true
            } else {
                self.shapes[base].exit = xi
                self.shapes[base].desc = d
            }
        } else {
            self.AddShape(g, sh, xi, d) else { fail ExitOom() }
        }
    }
    src := if use_delta { self.delta.Items()[0..self.delta_len] } else { self.full.Items()[0..self.full_len] }
    ExitAppend(mut self.body, src) else { fail ExitOom() }
    return d
}

// Grows scratch run `run` to at least `n` bytes (it never shrinks, so a run sized once is not refilled).
ExitScratch(run: mut List[u8], n: int): OutOfMemory!void {
    if run.Len() < n {
        try run.Resize(n, 0)
    }
}

// Appends `src` to `out`: one growth and one copy.
ExitAppend(out: mut List[u8], src: []u8): OutOfMemory!void {
    at := out.Len()
    try out.Resize(at + src.Len(), 0)
    (mut out.ItemsMut()[at..]).CopyFrom(src)
}

// The kind, site and lazy result of exit `x`: a poll's exit and a lazy exit record nothing (ExitNoKind); any other
// exit records its node's check kind at its site. Only a lazy exit's innermost frame names a pending register, and
// then its call's def is the result: anything else would leave the destination register `undefined` in the
// resumed frame, so it fails.
ExitHeadOf(g: &helios_ir.Graph, f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, x: helios_ir.MachExit): layout.CompileError!ExitHead {
    inst := f.InstAt(x.inst)
    n := inst.node
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || int(x.state) >= g.FrameStateCount() || inst.state != x.state || g.NodeAt(n).frame_state != x.state || (inst.flags & (helios_ir.InstExit | helios_ir.InstLazyExit)) == 0 {
        fail ExitBad()
    }
    pending := g.FrameStateAt(x.state).pending != helios_ir.NoReg
    op := g.Op(n)
    lazy := (inst.flags & helios_ir.InstLazyExit) != 0
    if (lazy && g.NodeAt(n).effect != helios_ir.Effect.Call) || (!lazy && g.NodeAt(n).effect != helios_ir.Effect.Check && op != helios_ir.Op.Exit && op != helios_ir.Op.Poll) {
        fail ExitBad()
    }
    none_recipe := helios_ir.Recipe(tag: helios_ir.RecipeTag.Undefined, reg: 0, kind: helios_ir.TagKind.Object, at: 0)
    var head := ExitHead(kind: ExitNoKind, site: helios_ir.Site(code: 0, offset: 0), has_result: false, result: none_recipe)
    if op != helios_ir.Op.Poll && !lazy {
        head.kind = u8(g.NodeAt(n).check)
        head.site = g.SiteOf(n)
    }
    if op == helios_ir.Op.Poll || !lazy || !pending {
        if pending {
            fail ExitBad()
        }
        return head
    }
    // A lazy exit: the result is read from where the call left it (its def operand).
    for k, o in f.Operands(x.inst) {
        if o.kind == helios_ir.OperandKind.Def {
            loc := alloc.OperandLoc(f, x.inst, k)
            rep := f.VregAt(o.vreg).rep
            if rep != g.RepOf(n) || rep == helios_ir.Rep.Word64 || rep == helios_ir.Rep.Index32 || f.VregAt(o.vreg).node != n {
                fail ExitBad()
            }
            head.result = helios_ir.Recipe.FromLocation(loc, rep, helios_ir.TagKind.Object) else { fail ExitBad() }
            head.has_result = true
            return head
        }
    }
    fail ExitBad()
}

// Fills `chain` with exit `x`'s frame states, innermost first, and checks their value counts against its recipes.
ExitEncoder.Chain(mut self, g: &helios_ir.Graph, x: helios_ir.MachExit): layout.CompileError!void {
    self.chain.Clear()
    var total: u64 = 0
    var fs := x.state
    for fs != helios_ir.NoFrameState {
        if int(fs) >= g.FrameStateCount() || self.chain.Len() >= g.FrameStateCount() {
            fail ExitBad()
        }
        st := g.FrameStateAt(fs)
        if int(st.nvalues) < helios_ir.FsRegs || (st.pending != helios_ir.NoReg && (st.pending == 0 || int(st.pending) > int(st.nvalues) - helios_ir.FsRegs)) {
            fail ExitBad()
        }
        total += u64(st.nvalues)
        self.chain.Push(fs) else { fail ExitOom() }
        fs = st.parent
    }
    if self.chain.Len() != int(x.nframes) || total != u64(x.nrecipes) {
        fail ExitBad()
    }
}

// Numbers the `Remat` objects `recipes` reach, in discovery order (an explicit stack: objects may name each other in
// cycles), into `objs` and `obj_ids`, and checks every recipe it passes, and the lazy result, against
// `ExitRecipeAllowed` (exit_format.mk), so whatever is encoded decodes.
ExitEncoder.CollectObjects(mut self, g: &helios_ir.Graph, f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, recipes: []helios_ir.Recipe, head: &ExitHead, vec: u32): layout.CompileError!void {
    self.stamp += 1
    self.objs.Clear()
    self.nfields = 0
    self.stack.Clear()
    if head.has_result && !ExitEncodeRecipe(f, alloc, head.result, ExitPlace.Result, vec) {
        fail ExitBad()
    }
    var at := 0
    var kept_cell := false
    var all_keep := true
    for k in 0..self.chain.Len() {
        fs := self.chain[self.chain.Len() - 1 - k]
        st := g.FrameStateAt(fs)
        nvalues := int(st.nvalues)
        for j, r in recipes[at..at + nvalues] {
            all_keep = all_keep && r.tag == helios_ir.RecipeTag.Keep
            if j == helios_ir.FsArgc {
                place := if k == 0 { ExitPlace.OuterArgc } else { ExitPlace.InlinedArgc }
                if !ExitRecipeAllowed(r, place) || !verify_rel.ExitArgcFits(g, f, fs, r) {
                    fail ExitBad()
                }
                continue
            }
            kept_cell = kept_cell || r.tag == helios_ir.RecipeTag.Keep
            n := g.FrameStateValue(fs, j)
            if st.pending != helios_ir.NoReg && j == helios_ir.FsThis + int(st.pending) && (n != helios_ir.NoNode || r.tag != helios_ir.RecipeTag.Undefined) {
                fail ExitBad()
            }
            if n != helios_ir.NoNode {
                rep := g.RepOf(n)
                // The current IR carries no reference kind on an Index32 producer.
                if rep == helios_ir.Rep.Word64 || rep == helios_ir.Rep.Index32 || rep == helios_ir.Rep.Addr || rep == helios_ir.Rep.Vec || rep == helios_ir.Rep.None {
                    fail ExitBad()
                }
                if r.tag == helios_ir.RecipeTag.Const {
                    c := ExitValueConstant(f, r) else { fail ExitBad() }
                    if c.rep != rep {
                        fail ExitBad()
                    }
                }
            }
            if !ExitEncodeRecipe(f, alloc, r, ExitPlace.Cell, vec) {
                fail ExitBad()
            }
            try self.Reach(alloc, r)
        }
        at += nvalues
    }
    if !ExitKeepFits(kept_cell, all_keep, Trunc[u32](self.chain.Len()), head.has_result) {
        fail ExitBad()
    }
    for self.stack.Len() > 0 {
        id := self.stack[self.stack.Len() - 1]
        _ = self.stack.Pop()
        o := alloc.RematAt(id)
        self.nfields += o.nfields
        for r in alloc.RematFields(o) {
            if !ExitEncodeRecipe(f, alloc, r, ExitPlace.Field, vec) {
                fail ExitBad()
            }
            try self.Reach(alloc, r)
        }
    }
}

// A recipe at a real exit must read only a value the frame, table or save area can supply.
ExitEncodeRecipe(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, r: helios_ir.Recipe, place: ExitPlace, vec: u32): bool {
    if !ExitRecipeAllowed(r, place) || !verify_rel.ExitJ27OperandFits(f, alloc, r) {
        return false
    }
    return match r.tag {
        .Const { ExitValueConstant(f, r).IsSome() }
        // OCT: indexed slot/register recipes require a verified reference kind, not produced yet.
        .SlotIdx | .RegIdx { false }
        .Xmm { (vec & (u32(1) << u32(r.reg))) == 0 }
        _ { true }
    }
}

// Numbers an object the first time a Remat recipe reaches it.
ExitEncoder.Reach(mut self, alloc: &helios_ir.MachAlloc, r: helios_ir.Recipe): layout.CompileError!void {
    if r.tag != helios_ir.RecipeTag.Remat {
        return
    }
    id := Trunc[u32](r.at)
    if int(id) >= alloc.RematCount() {
        fail ExitBad()
    }
    if self.obj_mark[int(id)] == self.stamp {
        return
    }
    self.obj_mark[int(id)] = self.stamp
    self.obj_ids[int(id)] = Trunc[u32](self.objs.Len())
    self.objs.Push(id) else { fail ExitOom() }
    self.stack.Push(id) else { fail ExitOom() }
}

// Writes the descriptor's flags, kind, its site unless it is innermost frame `inner`'s, then (`base` for a delta) its
// base index or its object and field counts, its frame count and its result recipe.
ExitWriteHead(w: mut ExitWriter, inner: &helios_ir.FrameState, nframes: int, nobjects: int, nfields: u32, obj_ids: []u32, head: &ExitHead, base: ?u32) {
    own_site := head.kind != ExitNoKind && (head.site.code != inner.code || head.site.offset != inner.offset)
    var flags: u8 = if head.has_result { ExitFlagResult } else { 0 }
    if base.IsSome() {
        flags |= ExitFlagBase
    }
    if own_site {
        flags |= ExitFlagSite
    }
    w.Byte(flags)
    w.Byte(head.kind)
    if own_site {
        w.Varint(head.site.code)
        w.Varint(head.site.offset)
    }
    if b := base {
        w.Varint(b)
    } else {
        w.Varint(Trunc[u32](nobjects))
        w.Varint(nfields)
    }
    w.Varint(Trunc[u32](nframes))
    if head.has_result {
        w.Recipe(head.result, obj_ids)
    }
}

// Writes one frame header.
ExitWriteFrame(w: mut ExitWriter, st: &helios_ir.FrameState) {
    w.Varint(st.code)
    w.Varint(st.offset)
    w.Varint(if st.pending == helios_ir.NoReg { 0 } else { st.pending + 1 })
    w.Varint(st.nvalues - Trunc[u32](helios_ir.FsRegs))
}

// The full form of the current exit into the first `full_len` bytes of `full`.
ExitEncoder.EncodeFull(mut self, g: &helios_ir.Graph, alloc: &helios_ir.MachAlloc, head: &ExitHead, recipes: []helios_ir.Recipe): OutOfMemory!void {
    nframes := self.chain.Len()
    try ExitScratch(mut self.full, ExitHeadMax + ExitFrameMax * nframes + ExitRecipeMax * (recipes.Len() + int(self.nfields)) + 2 * ExitVarintMax * self.objs.Len())
    var w := ExitWriter(buf: self.full.ItemsMut(), at: 0)
    ExitWriteHead(mut w, g.FrameStateAt(self.chain[0]), nframes, self.objs.Len(), self.nfields, self.obj_ids[..], head, none)
    var at := 0
    for k in 0..nframes {
        st := g.FrameStateAt(self.chain[nframes - 1 - k])
        ExitWriteFrame(mut w, st)
        n := int(st.nvalues)
        for r in recipes[at..at + n] {
            w.Recipe(r, self.obj_ids[..])
        }
        at += n
    }
    for id in self.objs.Items() {
        o := alloc.RematAt(id)
        w.Varint(o.shape)
        w.Varint(o.nfields)
        for r in alloc.RematFields(o) {
            w.Recipe(r, self.obj_ids[..])
        }
    }
    self.full_len = w.at
}

// The delta form of the current exit against `old`, the recipes of descriptor `base`, into the first `delta_len`
// bytes of `delta`: the frame headers, then the count of differing recipes and each with its gap.
ExitEncoder.EncodeDelta(mut self, g: &helios_ir.Graph, head: &ExitHead, recipes: []helios_ir.Recipe, old: []helios_ir.Recipe, base: u32): OutOfMemory!void {
    nframes := self.chain.Len()
    try ExitScratch(mut self.delta, ExitHeadMax + ExitFrameMax * nframes + ExitVarintMax + (ExitVarintMax + ExitRecipeMax) * recipes.Len())
    var w := ExitWriter(buf: self.delta.ItemsMut(), at: 0)
    ExitWriteHead(mut w, g.FrameStateAt(self.chain[0]), nframes, 0, 0, self.obj_ids[..], head, some(base))
    for k in 0..nframes {
        ExitWriteFrame(mut w, g.FrameStateAt(self.chain[nframes - 1 - k]))
    }
    var ndiff: u32 = 0
    for p, r in recipes {
        if !ExitSameRecipe(r, old[p]) {
            ndiff += 1
        }
    }
    w.Varint(ndiff)
    var next := 0
    for p, r in recipes {
        if !ExitSameRecipe(r, old[p]) {
            w.Varint(Trunc[u32](p - next))
            w.Recipe(r, self.obj_ids[..])
            next = p + 1
        }
    }
    self.delta_len = w.at
}
// FNV-1a over `b` (wrapping by design).
ExitHash(b: []u8): u32 {
    var h: u32 = 2166136261
    for c in b {
        h = (h ^ u32(c)) *% 16777619
    }
    return h
}

// The full form of descriptor `d`, from the archive.
ExitEncoder.ArchiveOf(&self, d: u32): []u8 from self {
    return self.archive.Items()[int(self.arch_at[int(d)])..int(self.arch_at[int(d) + 1])]
}

// The earlier descriptor whose full form equals `full` (hash `h`), or none.
ExitEncoder.Find(&self, h: u32): ?u32 {
    if self.table.Len() == 0 {
        return none
    }
    mask := self.table.Len() - 1
    var slot := int(h) & mask
    for self.table[slot] != 0 {
        d := self.table[slot] - 1
        if self.hashes[int(d)] == h && ExitBytesEqual(self.ArchiveOf(d), self.full.Items()[0..self.full_len]) {
            return some(d)
        }
        slot = (slot + 1) & mask
    }
    return none
}

// True when two byte runs are equal.
ExitBytesEqual(x: []u8, y: []u8): bool {
    if x.Len() != y.Len() {
        return false
    }
    for i, c in x {
        if c != y[i] {
            return false
        }
    }
    return true
}

// Records the full form of new descriptor `d` (hash `h`) in the archive and the hash table (kept at most half full).
ExitEncoder.Archive(mut self, h: u32, d: u32): OutOfMemory!void {
    if self.arch_at.Len() == 0 {
        try self.arch_at.Push(0)
    }
    try ExitAppend(mut self.archive, self.full.Items()[0..self.full_len])
    try self.arch_at.Push(Trunc[u32](self.archive.Len()))
    try self.hashes.Push(h)
    if (int(d) + 1) * 2 > self.table.Len() {
        size := if self.table.Len() == 0 { 16 } else { self.table.Len() * 2 }
        self.table.Clear()
        try self.table.Resize(size, 0)
        for k in 0..int(d) {
            self.Insert(self.hashes[k], Trunc[u32](k))
        }
    }
    self.Insert(h, d)
}

// Puts descriptor `d` (hash `h`) in the first free slot of its probe sequence.
ExitEncoder.Insert(mut self, h: u32, d: u32) {
    mask := self.table.Len() - 1
    var slot := int(h) & mask
    for self.table[slot] != 0 {
        slot = (slot + 1) & mask
    }
    self.table[slot] = d + 1
}

// The hash of the current exit's frame shape: its frame count and value counts.
ExitEncoder.ShapeHash(&self, g: &helios_ir.Graph): u32 {
    var h: u32 = 2166136261 ^ Trunc[u32](self.chain.Len())
    for fs in self.chain.Items() {
        h = (h ^ g.FrameStateAt(fs).nvalues) *% 16777619
    }
    return h
}

// The shape entry equal to the current exit's frame shape, or none. The shapes of one function are few (one per
// distinct inlining stack and register count), so a scan with a hash test first is enough.
ExitEncoder.FindShape(&self, g: &helios_ir.Graph, h: u32): ?int {
    for k, s in self.shapes.Items() {
        if s.hash != h || int(s.nframes) != self.chain.Len() {
            continue
        }
        var same := true
        for j, fs in self.chain.Items() {
            if self.shape_regs[int(s.at) + j] != g.FrameStateAt(fs).nvalues {
                same = false
                break
            }
        }
        if same {
            return some(k)
        }
    }
    return none
}

// Adds the current exit's frame shape with its first full descriptor `d` (allocation exit `xi`).
ExitEncoder.AddShape(mut self, g: &helios_ir.Graph, h: u32, xi: int, d: u32): OutOfMemory!void {
    at := Trunc[u32](self.shape_regs.Len())
    for fs in self.chain.Items() {
        try self.shape_regs.Push(g.FrameStateAt(fs).nvalues)
    }
    try self.shapes.Push(ExitShape(hash: h, at: at, nframes: Trunc[u32](self.chain.Len()), exit: xi, desc: d))
}

// The stream: the descriptor count, the offset table, the descriptors, in `a`.
ExitEncoder.Assemble(&self, a: &Arena): layout.CompileError![]u8 from a {
    n := self.starts.Len()
    head := 4 + 4 * n
    if head + self.body.Len() > 0xFFFF_FFFF {
        fail ExitOom()
    }
    var out := a.Slice[u8](head + self.body.Len()) else { fail ExitOom() }
    ExitPutU32(out, 0, Trunc[u32](n))
    for k, s in self.starts.Items() {
        ExitPutU32(out, 4 + 4 * k, Trunc[u32](head) + s)
    }
    (mut out[head..]).CopyFrom(self.body.Items())
    return out[..]
}

// Stores `v` little-endian at `pos` of `out`.
ExitPutU32(out: mut []u8, pos: int, v: u32) {
    out[pos] = Trunc[u8](v)
    out[pos + 1] = Trunc[u8](v >> 8)
    out[pos + 2] = Trunc[u8](v >> 16)
    out[pos + 3] = Trunc[u8](v >> 24)
}
