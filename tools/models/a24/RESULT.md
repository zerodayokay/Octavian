# A-24's probe: a protocol step over `oct_base.sync` costs what the step over `Atomic[T]` costs (L2-12)

- **Question** (17-testing.md section 10; L-247, L-285, L-286): does a protocol written generic over `oct_base.sync`
  and instantiated with its engine instance, `EngineSync` (Mk's atomics), compile to the same code as the step written
  directly over `Atomic[T]`?
- **Steps:** CT11.7's poke and take as `oct_exec.agents` writes them (`engine/exec/agents/interrupt.mk`), in
  `main/main.mk`: `PokeViaSync` and `TakeViaSync` over the interface, `PokeDirect` and `TakeDirect` over `Atomic[T]`.
- **Measured by:** the L3-H2-sim-stress-barrier writer, 2026-11-25, on the development PC (Windows 11, x86_64);
  provisional (static counts are deterministic for a fixed compiler and LLVM pin).
- **Mk pin:** `e4813f9180479f5dbe4e0554e4b0f136f80aba7c` (`MK_VERSION`), LLVM 21.1.8.
- **Build:** from a scratch directory, `F:\LuxJs-wt\L3-H2-sim-stress-barrier\tools\mk.ps1 build --release --debug
  F:\LuxJs-wt\L3-H2-sim-stress-barrier\tools\models\a24`.
- **Count:** `oct_bench count a24_probe.exe --fn main::<name>` (L0-31's counter, built from this tree by
  `.\tools\mk.ps1 build ./tools/bench`).

| Step | Over `oct_base.sync` | Over `Atomic[T]` | Difference |
|---|---|---|---|
| Poke (`FetchOr32` seq_cst, `Store` seq_cst) | 14 instructions, frame 0, no call | 14 instructions, frame 0, no call | 0 |
| Take (`Store` seq_cst, `Swap32` seq_cst) | 5 instructions, frame 0, no call | 5 instructions, frame 0, no call | 0 |

The disassemblies (`llvm-objdump -d --no-show-raw-insn`) are identical instruction for instruction: the poke is a
`lock cmpxchgl` loop for the `or` whose result is used, then `xchgq` for the seq_cst store; the take is `xchgq` then
`xchgl`. The generic form costs nothing, so no Mk hole is filed (a nonzero difference would have been).
