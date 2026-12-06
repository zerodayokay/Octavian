// Why: Verifies `count.ParseHexRange` and `count.DefaultPdbPath` helper behavior from `oct_tool_bench.main`.
// What: A `test` block checking hex range bounds and `.exe` -> `.pdb` path substitution.
// How: Imports `count` and asserts parsed `start`/`stop` addresses and derived PDB filenames.

import count

test "bench count helper formats hex range cleanly" (sys: &System) {
    rng := count.ParseHexRange("0x140001050..0x14000107f").Must()
    Assert(rng.start == 0x140001050)
    Assert(rng.stop == 0x14000107f)
    pdb := count.DefaultPdbPath(sys.arena, "l0_count_ref.exe").Must()
    Assert(pdb == "l0_count_ref.pdb")
}
