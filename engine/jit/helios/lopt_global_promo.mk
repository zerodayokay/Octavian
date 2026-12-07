// Loop global-slot scalar promotion, post-peel phi unboxing, and counted global-store strip-mining :
//
// 1. `LoptGlobalPromo` (runs before `Repr` in O2): for every reducible shaped loop with no non-`Poll` calls and no
// wildcard global writes, hoists read-only `LoadGlobal(slot)` to the preheader and promotes loop-carried
// `LoadGlobal(slot)` / `StoreGlobal(slot, v)` pairs to loop-header SSA `Phi`s while keeping `StoreGlobal` in
// place so every check, deopt, and `Poll` observes exact up-to-date global cells.
// 2. `O2UnboxBoxedPhis` (runs after `LoptPeel` in O2): after peeling turns a mixed-rep `Phi:Tagged` (entry from
// `LoadGlobal` / `OsrValue`, back-edge from `BoxInt32` / `BoxFloat64`) into an all-boxed `Phi:Tagged`, converts
// it to an unboxed `Phi:Int32` or `Phi:Float64` and cancels `Unbox*(Box*(...))` so `IvTable`, `RangeRefine`,
// `Bce`, `LoptOverflow`, `LoptStrength`, and `LoptUnroll` fire on top-level `var` and OSR loops.
// 3. `LoptGlobalSink` (runs after `LoptLicm` and before `LoptUnroll` in O2): strip-mines single-body counted,
// guard-free, call-free `StoreGlobal` loops (`step == 1`, `cmp == Lt`) with chunk stride `GlobalSinkStride`
// (1024), moving `StoreGlobal` and `Poll` to the outer chunk latch so every `Poll` / interrupt / exit observes
// 100% exact global values while the inner chunk loop runs register-only and unrolls 4x.

import helios_ir
import layout
import oct_heap.word

/// Maximum distinct global slots promoted per loop by `LoptGlobalPromo`.
export const GlobalPromoMaxSlots: int = 16

// Per-slot summary inside one loop.
struct GlobalPromoSlot {
    slot: u64
    has_load: bool
    has_store: bool
    stored_in_subloop: bool
    unguarded_on_entry: bool
    valid: bool
}

/// Loop global-to-SSA promotion pass (stepped, one loop per unit, innermost first).
export view struct LoptGlobalPromo {
    arena: &Arena
    facts: LoptFacts
    next: int
    promoted: int
    hoisted: int
    body_rpo: List[helios_ir.BlockId]
    chain: List[helios_ir.BlockId]
}

/// True when `g` contains any live `Op.LoadGlobal` (fast O(nodes) skip for functions without globals).
export GraphHasLoadGlobal(g: &helios_ir.Graph): bool {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && g.Op(n) == helios_ir.Op.LoadGlobal && g.NodeAt(n).imm != OsrDepCell {
            return true
        }
    }
    return false
}

/// True when `g` contains any live `Op.StoreGlobal` (fast O(nodes) skip for `LoptGlobalSink`).
export GraphHasStoreGlobal(g: &helios_ir.Graph): bool {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && g.Op(n) == helios_ir.Op.StoreGlobal && g.NodeAt(n).imm != OsrDepCell {
            return true
        }
    }
    return false
}

/// Creates a `LoptGlobalPromo` pass over `g` in `a`.
export LoptGlobalPromo.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!LoptGlobalPromo from a {
    facts := try LoptFacts.Build(a, g)
    nloops := facts.tree.Count()
    return LoptGlobalPromo(
        arena: a,
        facts: facts,
        next: nloops,
        promoted: 0,
        hoisted: 0,
        body_rpo: List[helios_ir.BlockId].New(a),
        chain: List[helios_ir.BlockId].New(a),
    )
}

/// Number of read-write global slots promoted to header SSA `Phi`s.
export LoptGlobalPromo.Promoted(&self): int {
    return self.promoted
}

/// Number of read-only global slots hoisted to loop preheaders.
export LoptGlobalPromo.Hoisted(&self): int {
    return self.hoisted
}

impl SteppedPass for LoptGlobalPromo {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := if budget < 1 { 1 } else { budget }
        for left > 0 && self.next > 0 {
            self.next -= 1
            left -= 1
            l := Trunc[u32](self.next)
            if LoptShaped(&*g, &self.facts.tree, l) {
                try self.VisitLoop(g, l)
            }
        }
        return if self.next > 0 { StepResult.More } else { StepResult.Done }
    }
}

// True when node `n` is a realm/unreached check that blocks hoisting or promoting a `LoadGlobal`.
// (`CheckFunction`, `CaseMiss`, and `IcMiss` cannot change the compiling realm or global-dict bounds.)
PromoBlocksReadOnlyHoist(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    nd := g.NodeAt(n)
    if nd.effect != helios_ir.Effect.Check {
        return false
    }
    if nd.op == helios_ir.Op.CheckSameRealm {
        return true
    }
    return match nd.check {
        .SameRealm | .Unreached { true }
        _ { false }
    }
}

// Collects `l`'s every-iteration dominator chain (latches' LCA up to header, header last) into `self.chain`.
LoptGlobalPromo.CollectEntryChain(mut self, l: LoopId): layout.CompileError!void {
    self.chain.Clear()
    h := self.facts.tree.LoopAt(l).header
    latches := self.facts.tree.Latches(l)
    if latches.Len() == 0 {
        return
    }
    limit := self.facts.rpo.order.Len() + 1
    var c := latches[0]
    var steps := 0
    for i in 1..latches.Len() {
        for c != h && c != helios_ir.NoBlock && !self.facts.dom.Dominates(c, latches[i]) {
            if steps >= limit {
                fail layout.CompileError.Internal()
            }
            steps += 1
            c = self.facts.dom.Idom(c)
        }
    }
    steps = 0
    for c != h && c != helios_ir.NoBlock {
        if steps >= limit {
            fail layout.CompileError.Internal()
        }
        steps += 1
        self.chain.Push(c) else { fail LoopOom() }
        c = self.facts.dom.Idom(c)
    }
    self.chain.Push(h) else { fail LoopOom() }
}

// Promotes eligible global slots of loop `l`.
LoptGlobalPromo.VisitLoop(mut self, g: mut helios_ir.Graph, l: LoopId): layout.CompileError!void {
    eff := LoptEffectsOf(&*g, &self.facts.tree, l)
    if eff.runs_script || eff.global_writes.all {
        return
    }
    var slots: [GlobalPromoMaxSlots]GlobalPromoSlot = [
        GlobalPromoSlot(slot: 0, has_load: false, has_store: false, stored_in_subloop: false, unguarded_on_entry: false, valid: false);
        GlobalPromoMaxSlots
    ]
    var nslots := 0
    var has_blocking_check := false
    for b in self.facts.tree.Body(l) {
        in_sub := self.facts.tree.InnermostOf(b) != l
        var n := g.First(b)
        for n != helios_ir.NoNode {
            nd := g.NodeAt(n)
            if PromoBlocksReadOnlyHoist(&*g, n) {
                has_blocking_check = true
            }
            if (nd.op == helios_ir.Op.LoadRaw || nd.op == helios_ir.Op.Atomic) && nd.locs.MayAlias(helios_ir.LocSet.Globals()) {
                return
            }
            if (nd.op == helios_ir.Op.LoadGlobal || nd.op == helios_ir.Op.StoreGlobal) && nd.imm != OsrDepCell {
                var idx := -1
                for k in 0..nslots {
                    if slots[k].slot == nd.imm {
                        idx = k
                        break
                    }
                }
                if idx < 0 {
                    if nslots >= GlobalPromoMaxSlots {
                        n = g.Next(n)
                        continue
                    }
                    idx = nslots
                    slots[idx] = GlobalPromoSlot(slot: nd.imm, has_load: false, has_store: false, stored_in_subloop: false, unguarded_on_entry: false, valid: true)
                    nslots += 1
                }
                if nd.op == helios_ir.Op.LoadGlobal {
                    slots[idx].has_load = true
                    if nd.rep != helios_ir.Rep.Tagged {
                        slots[idx].valid = false
                    }
                } else {
                    slots[idx].has_store = true
                    if in_sub {
                        slots[idx].stored_in_subloop = true
                    }
                    if g.InputCount(n) != 1 {
                        slots[idx].valid = false
                    } else {
                        v := g.Input(n, 0)
                        if v == helios_ir.NoNode || g.IsDead(v) || g.RepOf(v) != helios_ir.Rep.Tagged {
                            slots[idx].valid = false
                        }
                    }
                }
            }
            n = g.Next(n)
        }
    }
    if nslots == 0 {
        return
    }
    if has_blocking_check {
        // Order-aware analysis: walk the loop's every-iteration dominator chain from header down, stopping at the
        // first `CheckSameRealm`, `CheckKind.Unreached`, or non-header branch. Any `LoadGlobal(slot)` strictly before
        // that point executes unconditionally on entry and is safe to hoist (`B-3` loads after stay blocked).
        try self.CollectEntryChain(l)
        h := self.facts.tree.LoopAt(l).header
        var ci := self.chain.Len()
        var blocked := false
        for ci > 0 && !blocked {
            ci -= 1
            b := self.chain[ci]
            var n := g.First(b)
            for n != helios_ir.NoNode {
                if PromoBlocksReadOnlyHoist(&*g, n) {
                    blocked = true
                    break
                }
                nd := g.NodeAt(n)
                if nd.op == helios_ir.Op.LoadGlobal && nd.imm != OsrDepCell {
                    for k in 0..nslots {
                        if slots[k].slot == nd.imm {
                            slots[k].unguarded_on_entry = true
                            break
                        }
                    }
                }
                n = g.Next(n)
            }
            if !blocked && ci > 0 {
                nxt := self.chain[ci - 1]
                t := g.Terminator(b)
                if b != h && (t == helios_ir.NoNode || g.Op(t) != helios_ir.Op.Jump) {
                    blocked = true
                } else if g.Preds(nxt).Len() != 1 || g.Preds(nxt)[0] != b {
                    // Never step across a merge block whose side arms could hold a `CheckSameRealm`/`Unreached`.
                    blocked = true
                }
            }
        }
    }
    var changed := false
    for k in 0..nslots {
        s := slots[k]
        if !s.valid || !s.has_load {
            continue
        }
        if !s.has_store {
            if !has_blocking_check || s.unguarded_on_entry {
                try self.HoistReadOnly(g, l, s.slot)
                changed = true
            }
        } else if !s.stored_in_subloop && (!has_blocking_check || s.unguarded_on_entry) {
            if try self.PromoteSlot(g, l, s.slot) {
                changed = true
            }
        }
    }
    if changed {
        g.CompactForwarding()
    }
}

// Hoists all `LoadGlobal(slot)` in loop `l` into `l`'s preheader.
LoptGlobalPromo.HoistReadOnly(mut self, g: mut helios_ir.Graph, l: LoopId, slot: u64): layout.CompileError!void {
    pre := self.facts.tree.LoopAt(l).preheader
    pt := g.Terminator(pre)
    pre_ld := try g.InsertBefore(pt, helios_ir.Op.LoadGlobal, helios_ir.Rep.Tagged, helios_ir.NoInputs)
    try g.SetImm(pre_ld, slot)
    try g.SetLocs(pre_ld, helios_ir.LocSet.Globals())
    for bi in 0..self.facts.tree.Body(l).Len() {
        b := self.facts.tree.Body(l)[bi]
        var n := g.First(b)
        for n != helios_ir.NoNode {
            next := g.Next(n)
            if g.Op(n) == helios_ir.Op.LoadGlobal && g.NodeAt(n).imm == slot {
                try g.ReplaceUses(n, pre_ld)
                try g.Remove(n)
            }
            n = next
        }
    }
    self.hoisted += 1
}

// Collects `l`'s body blocks in ascending RPO order into `self.body_rpo`.
LoptGlobalPromo.CollectBodyRpo(mut self, l: LoopId): layout.CompileError!bool {
    self.body_rpo.Clear()
    for b in self.facts.rpo.order {
        if self.facts.tree.Contains(l, b) {
            self.body_rpo.Push(b) else { fail LoopOom() }
        }
    }
    return self.body_rpo.Len() > 0 && self.body_rpo[0] == self.facts.tree.LoopAt(l).header
}

// Promotes a read+written global `slot` in loop `l` to a header SSA `Phi` (keeping `StoreGlobal` for deopt/Poll soundness).
LoptGlobalPromo.PromoteSlot(mut self, g: mut helios_ir.Graph, l: LoopId, slot: u64): layout.CompileError!bool {
    if !(try self.CollectBodyRpo(l)) {
        return false
    }
    h := self.facts.tree.LoopAt(l).header
    pre := self.facts.tree.LoopAt(l).preheader
    // Verify every non-header block has at least one forward in-loop predecessor and no nested-header ambiguity.
    for i in 1..self.body_rpo.Len() {
        b := self.body_rpo[i]
        bpos := self.facts.rpo.index[int(b)]
        var fwd := 0
        var back := 0
        for p in g.Preds(b) {
            if !self.facts.tree.Contains(l, p) {
                return false
            }
            if self.facts.rpo.index[int(p)] < bpos {
                fwd += 1
            } else {
                back += 1
            }
        }
        if fwd == 0 || (back > 0 && fwd > 1) {
            return false
        }
    }
    nb := g.BlockCount()
    var out_val := self.arena.Slice[helios_ir.NodeId](nb) else { fail LoopOom() }
    out_val.Fill(helios_ir.NoNode)

    pt := g.Terminator(pre)
    pre_ld := try g.InsertBefore(pt, helios_ir.Op.LoadGlobal, helios_ir.Rep.Tagged, helios_ir.NoInputs)
    try g.SetImm(pre_ld, slot)
    try g.SetLocs(pre_ld, helios_ir.LocSet.Globals())
    hdr_phi := try g.AddPhi(h, helios_ir.Rep.Tagged)

    for i in 0..self.body_rpo.Len() {
        b := self.body_rpo[i]
        var cur := helios_ir.NoNode
        if b == h {
            cur = hdr_phi
        } else {
            bpos := self.facts.rpo.index[int(b)]
            np := g.Preds(b).Len()
            var first := helios_ir.NoNode
            var same := true
            var has_back := false
            for k in 0..np {
                p := g.Preds(b)[k]
                if self.facts.rpo.index[int(p)] >= bpos {
                    has_back = true
                    continue
                }
                v := out_val[int(p)]
                if first == helios_ir.NoNode {
                    first = v
                } else if v != first {
                    same = false
                }
            }
            if same || has_back {
                cur = first
            } else {
                mphi := try g.AddPhi(b, helios_ir.Rep.Tagged)
                for k in 0..np {
                    pk := g.Preds(b)[k]
                    try g.SetInput(mphi, k, out_val[int(pk)])
                }
                cur = mphi
            }
        }
        var n := g.First(b)
        for n != helios_ir.NoNode {
            next := g.Next(n)
            op := g.Op(n)
            if op == helios_ir.Op.LoadGlobal && g.NodeAt(n).imm == slot {
                try g.ReplaceUses(n, cur)
                try g.Remove(n)
            } else if op == helios_ir.Op.StoreGlobal && g.NodeAt(n).imm == slot {
                cur = g.Input(n, 0)
            }
            n = next
        }
        out_val[int(b)] = cur
    }
    nhp := g.Preds(h).Len()
    for k in 0..nhp {
        p := g.Preds(h)[k]
        if !self.facts.tree.Contains(l, p) {
            try g.SetInput(hdr_phi, k, pre_ld)
        } else {
            try g.SetInput(hdr_phi, k, out_val[int(p)])
        }
    }
    self.promoted += 1
    return true
}

// ---- Post-Peel Boxed-Phi Unboxing (`O2UnboxBoxedPhis`) ----

// Classification of a `Phi:Tagged`'s non-self inputs: `Int32` (all int32 boxes/consts), `Float64` (all number boxes/
// consts with at least one float64), `Bit` (all boolean boxes/consts), or `Tagged` (cannot unbox).
BoxedPhiTargetRep(g: &helios_ir.Graph, phi: helios_ir.NodeId, encoding_sensitive: bool): helios_ir.Rep {
    var has_i32 := false
    var has_f64 := false
    var has_bit := false
    for k in 0..g.InputCount(phi) {
        raw := g.Input(phi, k)
        if raw == helios_ir.NoNode || g.IsDead(raw) {
            return helios_ir.Rep.Tagged
        }
        x := IvStrip(g, raw)
        if x == helios_ir.NoNode || g.IsDead(x) {
            return helios_ir.Rep.Tagged
        }
        if x == phi {
            continue
        }
        nd := g.NodeAt(x)
        match nd.op {
            .BoxInt32 {
                if g.InputCount(x) != 1 || g.IsDead(g.Input(x, 0)) || g.RepOf(g.Input(x, 0)) != helios_ir.Rep.Int32 {
                    return helios_ir.Rep.Tagged
                }
                has_i32 = true
            }
            .BoxFloat64 {
                if g.InputCount(x) != 1 || g.IsDead(g.Input(x, 0)) || g.RepOf(g.Input(x, 0)) != helios_ir.Rep.Float64 {
                    return helios_ir.Rep.Tagged
                }
                has_f64 = true
            }
            .BoxBit {
                if g.InputCount(x) != 1 || g.IsDead(g.Input(x, 0)) || g.RepOf(g.Input(x, 0)) != helios_ir.Rep.Bit {
                    return helios_ir.Rep.Tagged
                }
                has_bit = true
            }
            .ConstTagged {
                if word.IsInt32(nd.imm) {
                    has_i32 = true
                } else if word.IsValidBoxedDouble(nd.imm) {
                    has_f64 = true
                } else if word.IsBoolean(nd.imm) {
                    has_bit = true
                } else {
                    return helios_ir.Rep.Tagged
                }
            }
            _ {
                return helios_ir.Rep.Tagged
            }
        }
    }
    if has_bit && !has_i32 && !has_f64 {
        return helios_ir.Rep.Bit
    }
    if has_bit {
        return helios_ir.Rep.Tagged
    }
    if has_i32 && !has_f64 {
        return helios_ir.Rep.Int32
    }
    if has_f64 {
        if has_i32 && encoding_sensitive {
            return helios_ir.Rep.Tagged
        }
        return helios_ir.Rep.Float64
    }
    return helios_ir.Rep.Tagged
}

// Extracts the unboxed (`Int32`, `Float64`, or `Bit`) operand for a boxed/const input `raw` of a post-peel phi, creating
// floating pure conversion/constant nodes when `floating` is true (else placing them at the end of `pred`).
UnboxPhiInput(g: mut helios_ir.Graph, raw: helios_ir.NodeId, old_phi: helios_ir.NodeId, new_phi: helios_ir.NodeId, rep: helios_ir.Rep, pred: helios_ir.BlockId, floating: bool): layout.CompileError!helios_ir.NodeId {
    x := IvStrip(&*g, raw)
    if x == old_phi {
        return new_phi
    }
    nd := *g.NodeAt(x)
    if nd.op == helios_ir.Op.BoxInt32 {
        y := g.Input(x, 0)
        if rep == helios_ir.Rep.Int32 {
            return y
        }
        if floating {
            return try g.Add(helios_ir.NoBlock, helios_ir.Op.Int32ToFloat64, helios_ir.Rep.Float64, [y][..])
        }
        return try g.InsertBefore(g.Terminator(pred), helios_ir.Op.Int32ToFloat64, helios_ir.Rep.Float64, [y][..])
    }
    if nd.op == helios_ir.Op.BoxFloat64 || nd.op == helios_ir.Op.BoxBit {
        return g.Input(x, 0)
    }
    // `ConstTagged` boolean, int32, or double.
    if rep == helios_ir.Rep.Bit && word.IsBoolean(nd.imm) {
        bit: u64 = if nd.imm == word.True { 1 } else { 0 }
        if floating {
            return try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstBit, helios_ir.Rep.Bit, bit, helios_ir.NoInputs)
        }
        n := try g.InsertBefore(g.Terminator(pred), helios_ir.Op.ConstBit, helios_ir.Rep.Bit, helios_ir.NoInputs)
        try g.SetImm(n, bit)
        return n
    }
    if word.IsInt32(nd.imm) {
        iv := word.UnboxInt32(nd.imm)
        if rep == helios_ir.Rep.Int32 {
            imm := u64(Trunc[u32](iv))
            if floating {
                return try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, imm, helios_ir.NoInputs)
            }
            n := try g.InsertBefore(g.Terminator(pred), helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, helios_ir.NoInputs)
            try g.SetImm(n, imm)
            return n
        }
        fbits := f64(iv).Bits()
        if floating {
            return try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, fbits, helios_ir.NoInputs)
        }
        n := try g.InsertBefore(g.Terminator(pred), helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, helios_ir.NoInputs)
        try g.SetImm(n, fbits)
        return n
    }
    fbits := word.UnboxDouble(nd.imm).Bits()
    if floating {
        return try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, fbits, helios_ir.NoInputs)
    }
    n := try g.InsertBefore(g.Terminator(pred), helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, helios_ir.NoInputs)
    try g.SetImm(n, fbits)
    return n
}

/// Unboxes `Phi:Tagged` nodes whose inputs are all `BoxInt32` / `BoxFloat64` / `BoxBit` / numeric or boolean
/// `ConstTagged` (such as loop phis immediately after `LoptPeel`) and cancels `Unbox*(Box*(...))` pairs.
/// Returns the number of phis unboxed.
export O2UnboxBoxedPhis(a: &Arena, g: mut helios_ir.Graph, floating: bool): layout.CompileError!int {
    var total := 0
    for _ in 0..4 {
        rpo := try helios_ir.ComputeRpo(&*g, a)
        var enc := SinkNoSkip
        var round := 0
        nn := g.NodeCount()
        for bi in 0..rpo.order.Len() {
            b := rpo.order[bi]
            var phi := g.FirstPhi(b)
            for phi != helios_ir.NoNode {
                next := g.Next(phi)
                if int(phi) < nn && g.RepOf(phi) == helios_ir.Rep.Tagged && g.InputCount(phi) == g.Preds(b).Len() {
                    if enc.Len() == 0 {
                        enc = try ReprEncodingUses(&*g, a)
                    }
                    sens := int(phi) < enc.Len() && enc[int(phi)]
                    rep := BoxedPhiTargetRep(&*g, phi, sens)
                    if rep != helios_ir.Rep.Tagged {
                        np := try g.AddPhi(b, rep)
                        npreds := g.Preds(b).Len()
                        for k in 0..npreds {
                            pred_b := g.Preds(b)[k]
                            v := try UnboxPhiInput(g, g.Input(phi, k), phi, np, rep, pred_b, floating)
                            try g.SetInput(np, k, v)
                        }
                        box_op := match rep {
                            .Int32 { helios_ir.Op.BoxInt32 }
                            .Bit { helios_ir.Op.BoxBit }
                            _ { helios_ir.Op.BoxFloat64 }
                        }
                        boxed := if floating {
                            try g.Add(helios_ir.NoBlock, box_op, helios_ir.Rep.Tagged, [np][..])
                        } else {
                            try ReprAtStart(g, b, box_op, helios_ir.Rep.Tagged, [np][..])
                        }
                        try g.ReplaceUses(phi, boxed)
                        try g.Remove(phi)
                        round += 1
                    }
                }
                phi = next
            }
        }
        if round == 0 {
            break
        }
        g.CompactForwarding()
        // Cancel `Unbox*(Box*(...))` exposed by the new unboxed phis.
        var cancelled := 0
        for i in 0..g.NodeCount() {
            n := Trunc[u32](i)
            if helios_ir.IsLiveNode(&*g, n) {
                if try ReprCancel(g, n) {
                    cancelled += 1
                }
            }
        }
        if cancelled > 0 {
            g.CompactForwarding()
        }
        total += round
    }
    return total
}

// Unwraps a `BoxInt32`, `BoxUint32`, or `BoxFloat64` node (leaving `BoxBit` boxed for 64-bit `ExitBit` safety).
O2UnboxableNode(g: &helios_ir.Graph, v: helios_ir.NodeId): ?helios_ir.NodeId {
    if v == helios_ir.NoNode || int(v) >= g.NodeCount() || g.IsDead(v) {
        return none
    }
    u := IvStrip(g, v)
    if u == helios_ir.NoNode || int(u) >= g.NodeCount() || g.IsDead(u) || g.InputCount(u) != 1 {
        return none
    }
    uop := g.Op(u)
    x := g.Input(u, 0)
    if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) {
        return none
    }
    ok := match uop {
        .BoxInt32 { g.RepOf(x) == helios_ir.Rep.Int32 }
        .BoxUint32 { g.RepOf(x) == helios_ir.Rep.Uint32 }
        .BoxFloat64 {
            if g.RepOf(x) != helios_ir.Rep.Float64 {
                false
            } else if g.Op(x) == helios_ir.Op.ConstFloat64 {
                // `ExitValueConstant` requires canonical NaN / valid boxed double bits (`exit_format.mk:109`).
                word.IsValidBoxedDouble(g.NodeAt(x).imm)
            } else {
                true
            }
        }
        _ { false }
    }
    return if ok { some(x) } else { none }
}

/// Unwraps `BoxInt32`, `BoxUint32`, and `BoxFloat64` entries inside every interned `FrameState` and inside every
/// floating `Op.RematObject` field input so `ExitEncode` encodes raw `RegI32`/`SlotI32`/`Xmm`/`SlotF64` directly,
/// eliminating live `Box*` instructions and `Tagged` spills across `Op.Poll` inside hot loops (`U2`). Leaves `BoxBit`
/// boxed so spilled `Rep.Bit` slots never risk 32-bit high-half garbage under 64-bit `ExitBit` decoding.
export O2UnboxFrameStates(g: mut helios_ir.Graph): layout.CompileError!int {
    var unboxed := 0
    for fsi in 0..g.FrameStateCount() {
        fs := Trunc[u32](fsi)
        nvals := int(g.FrameStateAt(fs).nvalues)
        for k in 0..nvals {
            if k == helios_ir.FsArgc {
                continue
            }
            if x := O2UnboxableNode(&*g, g.FrameStateValue(fs, k)) {
                try g.SetFrameStateValue(fs, k, x)
                unboxed += 1
            }
        }
    }
    for ni in 0..g.NodeCount() {
        n := Trunc[u32](ni)
        if !helios_ir.IsLiveNode(&*g, n) || g.Op(n) != helios_ir.Op.RematObject {
            continue
        }
        for fi in 0..g.InputCount(n) {
            if x := O2UnboxableNode(&*g, g.Input(n, fi)) {
                try g.SetInput(n, fi, x)
                unboxed += 1
            }
        }
    }
    return unboxed
}
