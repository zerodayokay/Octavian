// Why: verify that FlagIsolated code records enforce import-cell isolation rules in both the verifier
// and GenerateIsolatedWith.
//
// What: unit tests for FlagIsolated verification and isolated script compilation.
//
// How: checks acceptance of ImportCell captures with LdCellChecked and rejection of direct module-env,
// dynamic import, or super accesses.

import lumen
import prism
import spectrum.ops

test "L6-09 A10 verify: accepts FlagIsolated with ImportCell and rejects direct module access or bad ImportCell" (sys: &System) {
    // 1. Valid isolated record with ImportCell read via LdCellChecked.
    var cb := lumen.CodeBuilder.New(sys.arena, lumen.FunctionKind.Normal, 0)
    cb.SetFlags(lumen.FlagIsolated | lumen.FlagStrict)
    cb.SetRegisters(0, 1)
    cidx := cb.consts.AddImportCell(7, 2, 11).Must()
    cap := cb.AddCapture(lumen.CaptureKind.ImportCell, lumen.CaptureSrc.ImportCell, cidx).Must()
    _ = cb.Emit(ops.Op.LdCellChecked, [lumen.OpReg(1), lumen.OpCapture(u32(cap))][..]).Must()
    _ = cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    rec := cb.Build().Must()
    var v := Verifier.New(sys.arena)
    Verify(mut v, &rec, &TestLimits, &Alone).Must()

    // 2. Direct module access (LdModuleVar) in an isolated function is rejected.
    var cb_mod := lumen.CodeBuilder.New(sys.arena, lumen.FunctionKind.Normal, 0)
    cb_mod.SetFlags(lumen.FlagIsolated | lumen.FlagStrict)
    cb_mod.SetRegisters(0, 1)
    _ = cb_mod.Emit(ops.Op.LdModuleVar, [lumen.OpReg(1), lumen.OpIndex(0)][..]).Must()
    _ = cb_mod.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    rec_mod := cb_mod.Build().Must()
    match Verify(mut v, &rec_mod, &TestLimits, &Alone) {
        ok(_) { Assert(false) }
        err(_) { Assert(v.LastRejection().rule == Rule.FunctionKind) }
    }

    // 3. Direct module access even on a Module-kind record tagged FlagIsolated is rejected.
    var cb_mod2 := lumen.CodeBuilder.New(sys.arena, lumen.FunctionKind.Module, 0)
    cb_mod2.SetFlags(lumen.FlagIsolated | lumen.FlagStrict)
    cb_mod2.SetRegisters(0, 1)
    _ = cb_mod2.Emit(ops.Op.LdModuleVar, [lumen.OpReg(1), lumen.OpIndex(0)][..]).Must()
    _ = cb_mod2.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    rec_mod2 := cb_mod2.Build().Must()
    match Verify(mut v, &rec_mod2, &TestLimits, &Alone) {
        ok(_) { Assert(false) }
        err(_) { Assert(v.LastRejection().rule == Rule.FunctionKind) }
    }

    // 4. Non-isolated function using ImportCell is rejected.
    var cb_noniso := lumen.CodeBuilder.New(sys.arena, lumen.FunctionKind.Normal, 0)
    cb_noniso.SetFlags(lumen.FlagStrict)
    cb_noniso.SetRegisters(0, 1)
    cidx2 := cb_noniso.consts.AddImportCell(1, 0, 5).Must()
    cap2 := cb_noniso.AddCapture(lumen.CaptureKind.ImportCell, lumen.CaptureSrc.ImportCell, cidx2).Must()
    _ = cb_noniso.Emit(ops.Op.LdCellChecked, [lumen.OpReg(1), lumen.OpCapture(u32(cap2))][..]).Must()
    _ = cb_noniso.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    rec_noniso := cb_noniso.Build().Must()
    match Verify(mut v, &rec_noniso, &TestLimits, &Alone) {
        ok(_) { Assert(false) }
        err(_) { Assert(v.LastRejection().rule == Rule.Captures) }
    }

    // 5. Out-of-bounds ImportCell const index is rejected.
    var cb_bad := lumen.CodeBuilder.New(sys.arena, lumen.FunctionKind.Normal, 0)
    cb_bad.SetFlags(lumen.FlagIsolated | lumen.FlagStrict)
    cb_bad.SetRegisters(0, 1)
    cap3 := cb_bad.AddCapture(lumen.CaptureKind.ImportCell, lumen.CaptureSrc.ImportCell, 99).Must()
    _ = cb_bad.Emit(ops.Op.LdCellChecked, [lumen.OpReg(1), lumen.OpCapture(u32(cap3))][..]).Must()
    _ = cb_bad.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    rec_bad := cb_bad.Build().Must()
    match Verify(mut v, &rec_bad, &TestLimits, &Alone) {
        ok(_) { Assert(false) }
        err(_) { Assert(v.LastRejection().rule == Rule.TableIndexes) }
    }
}

view struct MemSink {
    a: &Arena
    recs: List[lumen.CodeRecord]
}

impl lumen.RecordSink for MemSink {
    Make(mut self, rec: &lumen.CodeRecord): lumen.LumenError!u32 {
        idx := Trunc[u32](self.recs.Len())
        bytes := try rec.Encode(self.a)
        copy := try lumen.DecodeCodeRecord(self.a, bytes.Items())
        try self.recs.Push(copy)
        return idx
    }
}

test "L6-09 A10 lumen GenerateIsolatedWith compiles ImportCell and verifies cleanly" (sys: &System) {
    src := "import { x } from './dep.mjs'; export function readX() { return x + 1; }"
    unit := prism.ParseModule(sys.arena, "m.mjs", src, prism.ParseOptions.Default()).Must()
    x_atom := unit.atoms.Lookup("x")
    Assert(x_atom != prism.NoAtom)
    var ids := sys.arena.Slice[u32](unit.atoms.Count()).Must()
    for i in 0..unit.atoms.Count() {
        ids[i] = Trunc[u32](Cast[u64](i))
    }
    map := lumen.IdentityAtoms(ids[..])
    imports := [lumen.ImportBindingMapEntry(local_atom: x_atom, module_id: 42, export_index: 3)]
    var sink := MemSink(a: sys.arena, recs: List[lumen.CodeRecord].New(sys.arena))
    fn_idx := lumen.GenerateIsolatedWith(sys.arena, &unit, 1, mut sink, &map, imports[..]).Must()
    rec := &sink.recs.Items()[int(fn_idx)]
    Assert((rec.flags & lumen.FlagIsolated) != 0)
    Assert(rec.captures.Len() == 1)
    Assert(rec.captures.Items()[0].kind == lumen.CaptureKind.ImportCell)

    // Encode to trusted-style image, verify, and check ImageImportCell fast reader.
    var v := Verifier.New(sys.arena)
    Verify(mut v, rec, &TestLimits, &Alone).Must()
    img := lumen.WriteImage(sys.arena, rec).Must()
    ic := lumen.ImageImportCell(img, 0).Must()
    Assert(ic.module_id == 42 && ic.export_index == 3 && ic.name_atom == x_atom)
}
