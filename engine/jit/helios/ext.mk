// Why: Selects the minimum-cost e-node for each acyclic e-graph equivalence class in a single linear pass.
// What: `Extraction` (`New`, `Graph`, `Done`, `Choice`, `Cost`, `Nodes`, `SteppedPass`) and `ExtractOpCost`.
// How: Evaluates `EgraphId` entries in topological creation order so every operand's optimal cost is already known, breaking cost ties by fewer nodes then lower e-node id and saturating costs to prevent exponential blowup across shared sub-DAGs.

import helios_ir
import layout
import tuning

/// The extraction of an e-graph, which it owns from intake on (elaboration takes both).
export view struct Extraction {
    eg: Egraph
    costs: tuning.OpCosts
    cost: mut []u32
    nodes: mut []u32
    choice: mut []EgraphId
    cursor: int
}

// The saturating sum of two costs or node counts.
ExtSatAdd(a: u32, b: u32): u32 {
    s := u64(a) + u64(b)
    return if s > 0xFFFF_FFFF { 0xFFFF_FFFF } else { Trunc[u32](s) }
}

// True when `imm` is a 64-bit constant an instruction's sign-extended 32-bit immediate holds.
ExtFitsImm32(imm: u64): bool {
    return (imm +% 0x8000_0000) <= 0xFFFF_FFFF
}

/// The cost of one e-node of pure op `op` with immediate `imm` under `costs` (an uncategorized op
/// not price takes the class of the instruction it selects to). O(1).
export ExtractOpCost(op: helios_ir.Op, imm: u64, costs: &tuning.OpCosts): u32 {
    return match op {
        .ConstInt32 | .ConstUint32 | .ConstBit | .ConstIndex32 { costs.const_imm }
        .ConstWord64 | .ConstTagged {
            if ExtFitsImm32(imm) { costs.const_imm } else { costs.const_wide }
        }
        // x86-64 has no floating-point immediate.
        .ConstFloat64 { costs.const_wide }
        .Int32Mul | .Word64Mul | .Int32MulFits | .Int32MulNotMinusZero { costs.int_mul }
        .Int32Div | .Int32Mod | .Int32DivFits | .Int32DivNotMinusZero | .Int32ModFits | .Int32ModNotMinusZero { costs.int_div }
        .Float64Add | .Float64Sub | .Float64Mul | .Float64Neg | .Float64Abs | .Float64Min | .Float64Max { costs.float_simple }
        .Float64Floor | .Float64Ceil | .Float64Trunc | .Float64Round | .Float64Fround { costs.float_simple }
        .Float64Eq | .Float64Ne | .Float64Lt | .Float64Le | .Float64IsInt32 | .Float64IsNaN { costs.float_simple }
        .Int32ToFloat64 | .Uint32ToFloat64 | .TruncateFloat64ToInt32 | .BoxFloat64 | .UnboxFloat64 { costs.float_simple }
        .Float64Div { costs.float_div }
        .Float64Sqrt { costs.float_sqrt }
        .Float64Mod | .Float64Pow { costs.float_libm }
        .VecSplat | .VecAdd | .VecSub | .VecMul | .VecDiv | .VecSqrt | .VecAnd | .VecOr | .VecXor | .VecShl | .VecSar | .VecShr { costs.vec }
        .VecMin | .VecMax | .VecCmpEq | .VecCmpLt | .VecSelect | .VecReduceAdd | .VecReduceAnd | .VecReduceOr { costs.vec }
        .VecReduceXor | .VecReduceMin | .VecReduceMax | .VecPackSat | .VecConvert { costs.vec }
        _ { costs.int_simple }
    }
}

/// The extraction state of `eg` (intake done) under `costs`, in `a`: three id-sized arrays.
export Extraction.New(a: &Arena, eg: Egraph, costs: tuning.OpCosts): layout.CompileError!Extraction from a, eg {
    if eg.failed || eg.depth != 0 {
        fail layout.CompileError.Internal()
    }
    n := eg.Count()
    var cost := a.Slice[u32](n) else { fail helios_ir.LimitError() }
    var nodes := a.Slice[u32](n) else { fail helios_ir.LimitError() }
    var choice := a.Slice[EgraphId](n) else { fail helios_ir.LimitError() }
    return Extraction(eg: eg, costs: costs, cost: cost, nodes: nodes, choice: choice, cursor: 0)
}

/// The e-graph extracted from.
export Extraction.Graph(&self): &Egraph from self {
    return &self.eg
}

/// True once every id has its choice.
export Extraction.Done(&self): bool {
    return self.cursor == self.choice.Len()
}

/// The chosen e-node or leaf of id `c` (`Done()` first).
export Extraction.Choice(&self, c: EgraphId): EgraphId {
    return self.choice[int(c)]
}

/// The cost of id `c`'s choice, saturated at 2^32 - 1.
export Extraction.Cost(&self, c: EgraphId): u32 {
    return self.cost[int(c)]
}

/// The number of e-nodes id `c`'s choice computes, counting a shared operand once per use (saturated).
export Extraction.Nodes(&self, c: EgraphId): u32 {
    return self.nodes[int(c)]
}

// True when id `x`'s choice beats id `y`'s: lower cost, then fewer nodes, then the lower chosen id.
Extraction.Better(&self, x: int, y: int): bool {
    if self.cost[x] != self.cost[y] {
        return self.cost[x] < self.cost[y]
    }
    if self.nodes[x] != self.nodes[y] {
        return self.nodes[x] < self.nodes[y]
    }
    return self.choice[x] < self.choice[y]
}

// Chooses for id `i`, whose operands are all chosen. Reads its 32-byte entry once.
Extraction.ChooseOne(mut self, i: int) {
    nd := self.eg.nodes[i]
    match nd.kind {
        .Leaf {
            self.cost[i] = 0
            self.nodes[i] = 0
            self.choice[i] = Trunc[u32](i)
        }
        .Union {
            l := int(nd.args[0])
            r := int(nd.args[1])
            pick := if self.Better(r, l) { r } else { l }
            self.cost[i] = self.cost[pick]
            self.nodes[i] = self.nodes[pick]
            self.choice[i] = self.choice[pick]
        }
        .Node {
            var c := ExtractOpCost(nd.op, nd.imm, &self.costs)
            var k: u32 = 1
            for x in nd.args {
                if x != EgraphNone {
                    c = ExtSatAdd(c, self.cost[int(x)])
                    k = ExtSatAdd(k, self.nodes[int(x)])
                }
            }
            self.cost[i] = c
            self.nodes[i] = k
            self.choice[i] = Trunc[u32](i)
        }
    }
}

impl SteppedPass for Extraction {
    /// Chooses for up to `budget` ids, in id order; `g` is not read (extraction works on the e-graph alone).
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        _ = g
        var left := if budget < 1 { 1 } else { budget }
        n := self.choice.Len()
        for left > 0 && self.cursor < n {
            self.ChooseOne(self.cursor)
            self.cursor += 1
            left -= 1
        }
        return if self.cursor == n { StepResult.Done } else { StepResult.More }
    }
}
