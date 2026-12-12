// Call-site hydration for Helios O2's builtin call intrinsics: a call site whose
// merged Ray/Glint feedback names exactly one target that is a builtin the lowering knows (`Math.floor`,
// `Array.prototype.push`, `String`) gets that target in its `SiteProfile`, as `PopulateHostFastHints` gives a bound
// host function's, in the compiled function and in every inlined callee. The lowering still checks the callee at run
// time (a `CheckFunction` guard, or the direct leaf's own check), so feedback can only choose the code, never its
// meaning.

import helios
import oct_front.lumen

// Fills the single-target profiles of the builtin call sites in `profs` from `sites` (a site the inliner or a host
// hint already filled keeps its targets).
HydrateBuiltinSitesInto(ords: &helios.LowBuiltinOrds, sites: []LiveCallSite, profs: mut []helios.SiteProfile) {
    for site in sites {
        if site.megamorphic || site.ntargets != 1 || (site.slot & WasmCallSiteTagBit) != 0 || int(site.slot) >= profs.Len() {
            continue
        }
        tgt := site.targets[0]
        if helios.LowBuiltinOf(ords, tgt) == helios.LowBuiltin.None {
            continue
        }
        if profs[int(site.slot)].ntargets == 0 {
            profs[int(site.slot)].ntargets = 1
            profs[int(site.slot)].targets[0] = tgt
        }
    }
}

// Hydrates the builtin call sites of `fn_index` (`prof_buf`) and of each inlined callee in a cluster whose
// native 0 is function `native_base`.
LiveTierState.HydrateBuiltinCallSites(
    &self,
    a: &Arena,
    native_base: u32,
    fn_index: u32,
    rec: &lumen.CodeRecord,
    prof_buf: mut []helios.SiteProfile,
    callees: mut LiveCallees,
) {
    ords := helios.LowResolveBuiltinOrds(native_base)
    sites := self.HarvestCallSamples(a, fn_index, rec)
    HydrateBuiltinSitesInto(&ords, sites.Items(), prof_buf)
    for ci in 0..callees.targets.Len() {
        t_sites := self.HarvestCallSamples(a, callees.targets[ci].index, &callees.targets[ci].rec)
        for site in &t_sites {
            slot := int(site.slot)
            if site.megamorphic || site.ntargets != 1 || (site.slot & WasmCallSiteTagBit) != 0 ||
                slot >= callees.targets[ci].profiles.Len() || helios.LowBuiltinOf(&ords, site.targets[0]) == helios.LowBuiltin.None {
                continue
            }
            if callees.targets[ci].profiles[slot].ntargets == 0 {
                callees.targets[ci].profiles[slot].ntargets = 1
                callees.targets[ci].profiles[slot].targets[0] = site.targets[0]
            }
        }
    }
}
