// Why: Generates Helios semantic lowering tables (`SemData`) from Spectrum operation specifications at compile time.
// What: Compile-time `gen gens.SemData(1..5)` invocations under `gens.HeliosFuel`.
// How: Splits Spectrum semantic table generation across five shards to stay within compile-time fuel budgets.

import oct_front.spectrum.gens

gen gens.SemData(1) fuel gens.HeliosFuel
gen gens.SemData(2) fuel gens.HeliosFuel
gen gens.SemData(3) fuel gens.HeliosFuel
gen gens.SemData(4) fuel gens.HeliosFuel
gen gens.SemData(5) fuel gens.HeliosFuel
