# Protocol models (02-heap.md HV3; 17-testing.md section 10)

External models of the heap protocols, run in T2 by `oct_protosim models` (L2-26) with the checker versions pinned in
`tools/tlc.version` and `tools/genmc.version`; never linked into the engine. `models.txt` lists each protocol, its
checker and its file; a protocol due by the milestone with no row, or a model that fails or does not run, fails the job.

| File | Protocol | Checker |
|---|---|---|
| `OS2Phases.tla`, `OS2Phases.cfg` | OS2's phases, the marking helpers and the final pause's bounded retries | TLC |
| `nu5_claim.c` | NU5's claim of a nursery cell by two parallel scavengers | GenMC (RC11) |
| `satb_buffers.c` | BR1's buffer hand-over and BR3's racing marks with the rescan fallback | GenMC (RC11) |
| `o5_hash_cas.c` | O5's identity-hash compare-and-swap | GenMC (RC11) |
| `t13_s17_order.c` | T13's breadcrumb publication and S17's monotone generalization | GenMC (RC11) |

```
oct_protosim models --root <repository> [--milestone L3]
```

Environment: `OCT_TLC_JAR` (the pinned `tla2tools.jar`; `java` on PATH) and `OCT_GENMC` (else `genmc` on PATH).

Results: owed. T2 is suspended (velocity mode, L-354), and neither TLC nor GenMC is installed on the development PC
(checked 2026-11-25: `oct_protosim models --root .` printed `error` for each of the five models and exited 1). The
first T2 run records each result with provenance (rule 12).

`a24/` holds A-24's probe (L2-12): one protocol step over `oct_base.sync` against the same step over `Atomic[T]`.
