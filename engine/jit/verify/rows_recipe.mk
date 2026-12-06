// Why: post-allocation exit recipes must faithfully rebuild every live and dead value in each frame state.
//
// What: RecipeRow, RecipeFinding, CheckRecipeForms, and VerifyRecipeForms.
//
// How: walks each exiting MachInst's frame-state chain alongside its MachAlloc recipes to verify counts,
// Keep/Undefined rules, boxable representations, constant values, Remat shapes, and operand locations.

import helios
import helios_ir
import layout
import verify_rel
import oct_heap.word

/// What a recipe-form finding is about.
export enum RecipeRow: u8 {
    /// An exiting instruction has no recipes in the allocation result.
    Missing
    /// The recipe count, frame count or exit operand count disagrees with the frame-state chain.
    Shape
    /// A dead register's recipe is not `Undefined`.
    Dead
    /// A live value's representation has no recipe form.
    Form
    /// A recipe's tag does not fit its value's representation or op.
    Mismatch
    /// A recipe reads another place than its value's exit operand is in.
    Location
}

/// One recipe-form finding: the row, the instruction and the recipe's index in its exit's list (0 when none).
export struct RecipeFinding {
    export row: RecipeRow
    export inst: u32
    export recipe: u32
}

// A finding.
ExitRecipeAt(row: RecipeRow, i: u32, k: int): ?RecipeFinding {
    return some(RecipeFinding(row: row, inst: i, recipe: Trunc[u32](k)))
}

// True when a value of representation `rep` can be rebuilt by a recipe (5.9's table).
ExitHasForm(rep: helios_ir.Rep): bool {
    return match rep {
        .Tagged | .Int32 | .Uint32 | .Float64 | .Bit { true }
        _ { false }
    }
}

// The row recipe `r` fails for live value `n` whose exit operand is vreg `v` in `loc`, or none.
ExitRecipeFits(g: &helios_ir.Graph, f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, n: helios_ir.NodeId, r: helios_ir.Recipe, v: helios_ir.Vreg, loc: helios_ir.Location): ?RecipeRow {
    rep := g.RepOf(n)
    if !ExitHasForm(rep) {
        return some(RecipeRow.Form)
    }
    op := g.Op(n)
    if op == helios_ir.Op.RematObject {
        return if r.tag == helios_ir.RecipeTag.Remat && ExitRematIs(g, alloc, n, r) { none } else { some(RecipeRow.Mismatch) }
    }
    if op == helios_ir.Op.RematArguments {
        return if r.tag == helios_ir.RecipeTag.Arguments { none } else { some(RecipeRow.Mismatch) }
    }
    if r.ReadsLocation() {
        return ExitRecipeReads(r, rep, loc)
    }
    fits := match r.tag {
        .Undefined { op == helios_ir.Op.ConstTagged && g.NodeAt(n).imm == word.Undefined }
        .True | .False {
            truth := r.tag == helios_ir.RecipeTag.True
            imm := g.NodeAt(n).imm
            (op == helios_ir.Op.ConstTagged && imm == word.BoxBool(truth)) || (op == helios_ir.Op.ConstBit && imm == (if truth { 1 } else { 0 }))
        }
        .Const { ExitRecipeConstant(g, f, n, r, v, loc) }
        _ { false }
    }
    return if fits { none } else { some(RecipeRow.Mismatch) }
}

// A constant recipe must name the actual operand's entry, with matching type and value at its producer.
ExitRecipeConstant(g: &helios_ir.Graph, f: &helios_ir.MachFunc, n: helios_ir.NodeId, r: helios_ir.Recipe, v: helios_ir.Vreg, loc: helios_ir.Location): bool {
    c := helios.ExitValueConstant(f, r) else { return false }
    if c.rep != g.RepOf(n) || c.bits != g.NodeAt(n).imm {
        return false
    }
    return match g.Op(n) {
        .ConstTagged | .ConstInt32 | .ConstUint32 | .ConstFloat64 | .ConstBit {
            (loc.kind == helios_ir.LocKind.Const && loc.at == r.at) || f.VregAt(v).konst == Trunc[u32](r.at)
        }
        _ { false }
    }
}

// True when `Remat` recipe `r` names an object of the table with `RematObject` node `n`'s shape and field count.
ExitRematIs(g: &helios_ir.Graph, alloc: &helios_ir.MachAlloc, n: helios_ir.NodeId, r: helios_ir.Recipe): bool {
    if r.at < 0 || int(r.at) >= alloc.RematCount() {
        return false
    }
    o := alloc.RematAt(Trunc[u32](r.at))
    return u64(o.shape) == g.NodeAt(n).imm && int(o.nfields) == g.InputCount(n)
}

// The row a reading recipe fails: `Mismatch` when its tag is not its representation's at that kind of place,
// `Location` when it reads another place.
ExitRecipeReads(r: helios_ir.Recipe, rep: helios_ir.Rep, loc: helios_ir.Location): ?RecipeRow {
    at := r.Location()
    want := helios_ir.Recipe.FromLocation(at, rep, r.kind) else { return some(RecipeRow.Mismatch) }
    if want.tag != r.tag {
        return some(RecipeRow.Mismatch)
    }
    if !at.Same(loc) {
        return some(RecipeRow.Location)
    }
    return none
}

/// The recipe-form row's first finding over `alloc` (an allocation of `f`, whose exits name frame states of `g`), or
/// none. Scratch from `a`.
export CheckRecipeForms(g: &helios_ir.Graph, f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, a: &Arena): layout.CompileError!?RecipeFinding {
    var chain := List[helios_ir.FrameStateId].New(a)
    for ii in 0..f.InstCount() {
        i := Trunc[u32](ii)
        inst := f.InstAt(i)
        if (inst.flags & (helios_ir.InstExit | helios_ir.InstLazyExit)) == 0 {
            // Recipes for an instruction that cannot exit: the encoder would give it a descriptor nothing uses.
            if alloc.ExitOf(i).IsSome() {
                return ExitRecipeAt(RecipeRow.Shape, i, 0)
            }
            continue
        }
        x := alloc.ExitOf(i) else { return ExitRecipeAt(RecipeRow.Missing, i, 0) }
        // The recipes rebuild the instruction's own frame state, the one its exit resumes at.
        if x.state != inst.state {
            return ExitRecipeAt(RecipeRow.Shape, i, 0)
        }
        if found := try ExitCheckOne(g, f, alloc, x, mut chain) {
            return some(found)
        }
    }
    return none
}

// True when every recipe is `Keep`: an in-place exit of an OSR or resume entry (5.10, 5.11), which leaves the Lumen
// frame as it was received.
ExitAllKeep(recipes: []helios_ir.Recipe): bool {
    for r in recipes {
        if r.tag != helios_ir.RecipeTag.Keep {
            return false
        }
    }
    return true
}

// The first finding of one exit.
ExitCheckOne(g: &helios_ir.Graph, f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, x: helios_ir.MachExit, chain: mut List[helios_ir.FrameStateId]): layout.CompileError!?RecipeFinding {
    // The chain, innermost first, its value count and its live value count.
    chain.Clear()
    var total := 0
    var live := 0
    var fs := x.state
    for fs != helios_ir.NoFrameState {
        if int(fs) >= g.FrameStateCount() || chain.Len() >= g.FrameStateCount() {
            return ExitRecipeAt(RecipeRow.Shape, x.inst, 0)
        }
        chain.Push(fs) else { fail layout.CompileError.Internal() }
        st := g.FrameStateAt(fs)
        if int(st.nvalues) < helios_ir.FsRegs || (st.pending != helios_ir.NoReg && (st.pending == 0 || int(st.pending) > int(st.nvalues) - helios_ir.FsRegs)) {
            return ExitRecipeAt(RecipeRow.Shape, x.inst, 0)
        }
        total += int(st.nvalues)
        for v in 0..int(st.nvalues) {
            if g.FrameStateValue(fs, v) != helios_ir.NoNode {
                live += 1
            }
        }
        fs = st.parent
    }
    recipes := alloc.ExitRecipes(x)
    ops := f.Operands(x.inst)
    nops := ops.Len()
    if chain.Len() == 0 || chain.Len() != int(x.nframes) || recipes.Len() != total || nops < live {
        return ExitRecipeAt(RecipeRow.Shape, x.inst, 0)
    }
    all_keep := ExitAllKeep(recipes)
    var op := nops - live
    // Frame j (innermost first) starts at the recipes of every frame outside it.
    var outside := total
    for j in 0..chain.Len() {
        st := g.FrameStateAt(chain[j])
        outside -= int(st.nvalues)
        for v in 0..int(st.nvalues) {
            k := outside + v
            r := recipes[k]
            n := g.FrameStateValue(chain[j], v)
            if v == helios_ir.FsArgc {
                if !verify_rel.ExitArgcFits(g, f, chain[j], r) {
                    return ExitRecipeAt(RecipeRow.Mismatch, x.inst, k)
                }
                if n != helios_ir.NoNode {
                    op += 1
                }
                continue
            }
            if st.pending != helios_ir.NoReg && v == helios_ir.FsThis + int(st.pending) && (n != helios_ir.NoNode || r.tag != helios_ir.RecipeTag.Undefined) {
                return ExitRecipeAt(RecipeRow.Mismatch, x.inst, k)
            }
            if all_keep {
                if n != helios_ir.NoNode && !ExitHasForm(g.RepOf(n)) {
                    return ExitRecipeAt(RecipeRow.Form, x.inst, k)
                }
                continue
            }
            if n == helios_ir.NoNode {
                if r.tag != helios_ir.RecipeTag.Undefined {
                    return ExitRecipeAt(RecipeRow.Dead, x.inst, k)
                }
                continue
            }
            if ops[op].kind != helios_ir.OperandKind.Use {
                return ExitRecipeAt(RecipeRow.Shape, x.inst, k)
            }
            vr := ops[op].vreg
            if f.VregAt(vr).node != n && f.VregAt(vr).node != helios_ir.NoNode {
                return ExitRecipeAt(RecipeRow.Shape, x.inst, k)
            }
            if row := ExitRecipeFits(g, f, alloc, n, r, vr, alloc.OperandLoc(f, x.inst, op)) {
                return ExitRecipeAt(row, x.inst, k)
            }
            op += 1
        }
    }
    return none
}

/// Runs the recipe-form row and fails with `CompileError.Verify` at a finding.
export VerifyRecipeForms(g: &helios_ir.Graph, f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, a: &Arena): layout.CompileError!void {
    found := try CheckRecipeForms(g, f, alloc, a)
    if found.IsSome() {
        fail layout.CompileError.Verify()
    }
}
