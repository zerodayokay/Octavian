// Why: Feeds observed monomorphic leaf call targets into live Helios O2 compilation so hot helper calls inline directly.
// What: `LiveSampleCall`, `LiveInlineTarget`, `LiveCallees`, `LiveInlineLeaf`, and `LiveTierState.InlineInputs`.
// How: Records monomorphic scalar callee targets per call slot, validates pure leaf bytecodes and arity bounds, and builds `helios.InlineCallees` profiles for O2 inlining.

import helios
import helios_ir
import layout
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops

// Only scalar function indices enter the feedback table.
LiveSampleCall(ctx: uint, caller: u32, slot: u32, target: u32) {
    sample := (caller: caller, slot: slot, target: target)
    _ = WithLiveTierRuntime[(caller: u32, slot: u32, target: u32)](ctx, &sample,
        fn(st: mut LiveTierState, s: &(caller: u32, slot: u32, target: u32)): LiveHookOut {
            hi := st.FindOrAddHot(s.caller) else { return LiveHookOut.Ok(v: false) }
            sites := mut st.hot_fns.ItemsMut()[hi].calls
            for i in 0..sites.Len() {
                if sites[i].slot == s.slot {
                    if sites[i].target != s.target { sites[i].polymorphic = true }
                    return LiveHookOut.Ok(v: true)
                }
            }
            if sites.Len() < 64 {
                sites.Push(LiveCallSite(slot: s.slot, target: s.target, polymorphic: false)) else {}
            }
            return LiveHookOut.Ok(v: true)
    })
}

view struct LiveInlineTarget {
    index: u32
    rec: lumen.CodeRecord
    profiles: []helios.SiteProfile
}

view struct LiveCallees {
    targets: List[LiveInlineTarget]
}

impl helios.InlineCallees for LiveCallees {
    Callee(&self, fn_index: u32): ?helios.InlineCallee from self {
        for t in &self.targets {
            if t.index == fn_index {
                return some(helios.InlineCallee(input: helios.CompileInput(rec: &t.rec, profiles: t.profiles),
                    has_feedback: true, rest: false, no_debug: helios.BuildNoCell, closure_shape: helios.NoFunctionShape))
            }
        }
        return none
    }
}

// Leaf bytecodes whose lowering only uses the inline frame's SSA values.
LiveInlineLeaf(rec: &lumen.CodeRecord): bool {
    if rec.suspends.Len() != 0 || rec.handlers.Len() != 0 || rec.reg_count > 16 || rec.captures.Len() != 0 {
        return false
    }
    code := rec.code.Items()
    var pc: u32 = 0
    for int(pc) < code.Len() {
        ins := lumen.DecodeInstruction(code, pc) else { return false }
        match ins.op {
            .Mov | .Add | .Sub | .Mul | .LdUndef | .LdInt | .Return {}
            _ { return false }
        }
        pc += ins.len
    }
    return true
}

LiveTierState.InlineInputs(&self, a: &Arena, env: &runtime.Env, caller: u32, outer: &lumen.CodeRecord,
    profiles: mut []helios.SiteProfile): layout.CompileError!LiveCallees from a {
    var out := LiveCallees(targets: List[LiveInlineTarget].New(a))
    for hot in &self.hot_fns {
        if hot.fn_index != caller { continue }
        for site in &hot.calls {
            if site.polymorphic || int(site.slot) >= profiles.Len() || self.IsDebugDisabled(site.target) { continue }
            rec := ReadVerifiedHeliosRecord(a, &*env.code, site.target) else { continue }
            if !LiveInlineLeaf(&rec) { continue }
            // Rebuilt inline frames currently carry only declared arguments.
            code := outer.code.Items()
            var pc: u32 = 0
            var accepted := false
            for int(pc) < code.Len() {
                ins := lumen.DecodeInstruction(code, pc) else { break }
                if ins.op == ops.Op.Call || ins.op == ops.Op.CallUndefThis {
                    run := if ins.op == ops.Op.Call { 3 } else { 2 }
                    if ins.operands[run + 1].val == i64(site.slot) && ins.operands[run].count <= u32(rec.param_count) {
                        accepted = true
                        break
                    }
                }
                pc += ins.len
            }
            if !accepted { continue }
            profiles[int(site.slot)].ntargets = 1
            profiles[int(site.slot)].targets[0] = site.target
            if out.Callee(site.target).IsSome() { continue }
            empty: [0]helios.SiteProfile = []
            (img: _, profs: child) := try PrepareHeliosProfiles(a, &*env.code, &self.ledger, site.target, empty[..])
            out.targets.Push(LiveInlineTarget(index: site.target, rec: rec, profiles: child[..])) else { fail helios_ir.LimitError() }
        }
        break
    }
    return out
}
