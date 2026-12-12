# Heap and agent protocol checks

Each row of [models.txt](models.txt) names an external model. The [simulation runner](../protosim/models/models.mk) exercises the same protocol one shared operation at a time. The two checks answer different questions. An interleaving can expose a missed wake. A memory model can also expose missing synchronization even if the interleaving looks harmless.

## Run on Linux

Install Mk as described in [Build and test](../../doc/building.md). Provide Java on the path, the [TLC archive](../tlc.version) and a Linux build of [GenMC](../genmc.version). GenMC uses Clang to translate the small programs in this directory. None of them links into Octavian.

```sh
mk build -j 4 --release ./tools/protosim
export OCT_TLC_JAR=/path/to/tla2tools.jar
export OCT_GENMC=/path/to/genmc
./oct_protosim report --milestone L8 --tier t2
```

The runner verifies the jar digest and the GenMC version before running the models. A missing entry, checker failure or counterexample fails the report. To run only the deterministic scheduler, use `./oct_protosim sim`. To repeat one schedule, use `./oct_protosim replay --protocol "A24 users" --seed 42`.

## What the checks cover

| File | Race or state transition | Search |
| --- | --- | ---: |
| [OS2Phases](OS2Phases.tla) | Marking helpers, a final pause and its four retries | 213 states |
| [PCPublicPhases](PCPublicPhases.tla) | Agent joins, roots, drain acknowledgements and the move to sweeping | 2,684 states |
| [WK7PublicWeak](WK7PublicWeak.tla) | All four combinations of a rooted key and a live weak map | 21 states |
| [nu5_claim.c](nu5_claim.c) | Two helpers claim one copy and publish its index and forwarding bit together | 8 executions |
| [satb_buffers.c](satb_buffers.c) | Buffer publication and two competing marks with a rescan fallback | 2 executions |
| [o5_hash_cas.c](o5_hash_cas.c) | Two first hashes of a shared object | 4 executions |
| [t13_s17_order.c](t13_s17_order.c) | String index publication and field feedback after code invalidation | 24 executions |
| [a14_mutex.c](a14_mutex.c) | One contender sets the parking bit during unlock | 4 executions |
| [a24_users.c](a24_users.c) | A handle checks a slot as it closes and gains a new occupant | 10 executions |
| [a25_claim.c](a25_claim.c) | A parked scan competes with an agent resuming work | 4 executions |
| [a39_wait.c](a39_wait.c) | A waiter checks the value as the notifier locks the bucket | 3 executions |
| [ct117_poke.c](ct117_poke.c) | Two interrupts arrive as the agent restores its stack limit | 22 executions |

On 12 December 2026 the combined command above passed all 12 models and one million scheduler seeds per protocol with search depth 12. The run used x86-64 Debian under WSL, Mk 0.11.1, TLC 2.19 from the TLA+ tools 1.7.4 release, OpenJDK 21 and GenMC 0.20.0 with LLVM 19.1.7. The search column gives TLC's distinct reachable states with the checked-in configurations and GenMC's complete executions under `--rc11 --disable-estimation`. A state count and a schedule count measure different things.

These models bound the number of participants and operations. For example, the private cycle allows at most three cells and two helpers. The public cycle allows three agent slots and two extra buffer pushes. The scanner claim checks a protocol used by the simulator. These checks cannot establish that every execution of a real application is safe.
