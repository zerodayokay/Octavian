// Why: verify static cell register typing and TDZ-capable checked-load enforcement across local cells,
// captures, and reused scope registers.
//
// What: CellUse fixtures and unit tests for cell typing rules.
//
// How: builds minimal cell records and generated scope-reuse programs, asserting exact pass/reject
// outcomes.

import lumen
import spectrum.ops
import prism
import spectrum.sem

// The instruction a CellRecord holds between making its cell and returning.
enum CellUse {
    // LdLocalCell r3, r4.
    Load
    // StLocalCell r4, r2.
    Store
    // LdLocalCell r3, r5: r5 is no cell register.
    LoadNonCell
    // StLocalCell r5, r2.
    StoreNonCell
    // Mov r4, r2: a write of the cell register by another opcode than NewCell.
    MoveOverCell
    // NewCell r5, r2: NewCell into a register that is no cell register.
    NewCellInNonCell
    // LdLocalCellChecked r3, r4.
    CheckedLoad
    // StLocalCellChecked r4, r2.
    CheckedStore
    // LdLocalCellChecked r3, r5: r5 is no cell register.
    CheckedLoadNonCell
}

// The rule broken by a record whose r4 is a cell register (`names`, TDZ-capable when `tdz`) made by NewCell from
// r2, then `use`, then a Return of r3; none when it passes.
CellRule(v: mut Verifier, a: &Arena, tdz: bool, use: CellUse): lumen.LumenError!?Rule {
    var cb := Strict(a)
    try E1(mut cb, ops.Op.LdUndef, R(2))
    try E1(mut cb, ops.Op.LdUndef, R(5))
    try E2(mut cb, ops.Op.NewCell, R(4), R(2))
    match use {
        .Load { try E2(mut cb, ops.Op.LdLocalCell, R(3), R(4)) }
        .Store { try E2(mut cb, ops.Op.StLocalCell, R(4), R(2)) }
        .LoadNonCell { try E2(mut cb, ops.Op.LdLocalCell, R(3), R(5)) }
        .StoreNonCell { try E2(mut cb, ops.Op.StLocalCell, R(5), R(2)) }
        .MoveOverCell { try E2(mut cb, ops.Op.Mov, R(4), R(2)) }
        .NewCellInNonCell { try E2(mut cb, ops.Op.NewCell, R(5), R(2)) }
        .CheckedLoad { try E2(mut cb, ops.Op.LdLocalCellChecked, R(3), R(4)) }
        .CheckedStore { try E2(mut cb, ops.Op.StLocalCellChecked, R(4), R(2)) }
        .CheckedLoadNonCell { try E2(mut cb, ops.Op.LdLocalCellChecked, R(3), R(5)) }
    }
    try E1(mut cb, ops.Op.LdUndef, R(3))
    try E1(mut cb, ops.Op.Return, R(3))
    try cb.AddName(1, lumen.NamePlace.Cell, 4)
    if tdz {
        try cb.MarkTdzName(0)
    }
    rec := try cb.Build()
    return RuleOf(v, &rec, &Alone)
}

test "cell typing: local-cell opcodes name a cell register, which only NewCell writes, and NewCell writes no other" (sys: &System) {
    var v := Verifier.New(sys.arena)
    Assert(CellRule(mut v, sys.arena, false, CellUse.Load).Must().IsNone())
    Assert(CellRule(mut v, sys.arena, false, CellUse.Store).Must().IsNone())
    for bad in [CellUse.LoadNonCell, CellUse.StoreNonCell, CellUse.MoveOverCell, CellUse.NewCellInNonCell, CellUse.CheckedLoadNonCell] {
        Assert(Is(CellRule(mut v, sys.arena, false, bad).Must(), Rule.OperandTypes))
    }
}

test "cell typing: an unchecked load of a TDZ-capable local cell is LV14's, the checked pair passes; a store initializes" (sys: &System) {
    var v := Verifier.New(sys.arena)
    Assert(Is(CellRule(mut v, sys.arena, true, CellUse.Load).Must(), Rule.Tdz))
    Assert(CellRule(mut v, sys.arena, true, CellUse.Store).Must().IsNone())
    for tdz in [false, true] {
        Assert(CellRule(mut v, sys.arena, tdz, CellUse.CheckedLoad).Must().IsNone())
        Assert(CellRule(mut v, sys.arena, tdz, CellUse.CheckedStore).Must().IsNone())
    }
}

test "cell typing: an unchecked LdCell of a TDZ-capable capture is rejected (LV14), the checked one and a var's pass" (sys: &System) {
    var v := Verifier.New(sys.arena)
    for tdz in [false, true] {
        for checked in [false, true] {
            var cb := Strict(sys.arena)
            _ = cb.AddCapture(lumen.CaptureKind.Cell, lumen.CaptureSrc.ParentCell, 4).Must()
            if tdz {
                cb.MarkTdzCapture(0).Must()
            }
            op := if checked { ops.Op.LdCellChecked } else { ops.Op.LdCell }
            E2(mut cb, op, R(3), lumen.OpCapture(0)).Must()
            E1(mut cb, ops.Op.Return, R(3)).Must()
            got := RuleOf(mut v, &cb.Build().Must(), &Alone)
            Assert(if tdz && !checked { Is(got, Rule.Tdz) } else { got.IsNone() })
        }
    }
}

test "cell typing: a ParentCell capture names a cell register of the parent (LV12)" (sys: &System) {
    var v := Verifier.New(sys.arena)
    for src in [u32(4), u32(5)] {
        var cb := Strict(sys.arena)
        f := cb.consts.AddFunction(3).Must()
        s := cb.AllocSlot(sem.SlotKind.Alloc).Must()
        E1(mut cb, ops.Op.LdUndef, R(2)).Must()
        E1(mut cb, ops.Op.LdUndef, R(5)).Must()
        E2(mut cb, ops.Op.NewCell, R(4), R(2)).Must()
        E3(mut cb, ops.Op.CreateClosure, R(3), lumen.OpConst(f), lumen.OpSlot(s)).Must()
        E1(mut cb, ops.Op.Return, R(3)).Must()
        cb.AddName(1, lumen.NamePlace.Cell, 4).Must()
        caps := [lumen.CaptureDesc(kind: lumen.CaptureKind.Cell, src_kind: lumen.CaptureSrc.ParentCell, index: src)]
        got := RuleOf(mut v, &cb.Build().Must(), &Kids(caps: caps[..]))
        // r4 is the cell register; r5 holds an ordinary value.
        Assert(if src == 4 { got.IsNone() } else { Is(got, Rule.Captures) })
    }
}

test "cell typing accepts the generator's records where sibling scopes reuse registers for cells and plain bindings" (sys: &System) {
    a := sys.arena
    var v := Verifier.New(a)
    srcs := [
        "function f() { { let a = 1; g = () => { a = 2 } } { let b = 3; b = b + 1; return b } }",
        "function f() { for (let i = 0; i < 3; i++) { g = () => i } { let c = 1; c++; return c } }",
        "function f() { { var x = 1; g = () => x } { let y = 2; h = () => y } { let z = 3; return z } }",
        "function f() { { let p = 1; p++ } { let q = 2; g = () => { q = 3 } } { let r = 4; return r } }",
    ]
    for src in srcs {
        unit := prism.ParseScript(a, "t.js", src, prism.ParseOptions.Default()).Must()
        var g := GenRecords(a: a, recs: List[lumen.CodeRecord].New(a))
        _ = lumen.GenerateScript(a, &unit, mut g).Must()
        for j in 0..g.recs.Len() {
            Verify(mut v, &g.recs.Items()[j], &GenLimits, &g) else {
                r := v.LastRejection()
                sys.Print("{src} record {j}: {rule} at pc {pc}\n", (src: src, j: j, rule: RuleId(r.rule), pc: r.pc)) else {}
                Assert(false)
            }
        }
    }
}
