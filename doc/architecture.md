# From source to machine code

On the third pass through this loop, `subtotal(425, 3)` returns `1275`. On pass 99,999 the arguments and the answer are the same. The CPU may be running different instructions.

Save this as `subtotal.js`.

<!-- example: subtotal.js -->
```js
function subtotal(cents, qty) { return cents * qty }

let sum = 0
for (let i = 0; i < 100000; i++) {
  sum += subtotal(425, (i % 3) + 1)
}
print(sum, subtotal(425, 3))
```

<EngineFigure>
  <img src="./assets/execution.svg" width="840" height="600" alt="Prism parses subtotal. Lumen emits bytecode for verification and Ray interprets it. Glint and Helios can compile hot functions. A failed guard can return control to Ray.">
</EngineFigure>

## Before the first call

**Prism** reads the source and checks its grammar. A file extension and the host's choice of script or module determine which grammar applies. For TypeScript, Prism handles type syntax here. The compiler needs the multiplication at run time. It has no use for a type annotation on `cents`.

**Lumen** assigns registers to the operands, emits a multiply instruction and records a feedback site. Each function gets a bytecode record. The outer script has its own record for the loop, the function calls and `print`. Source positions let the debugger turn an instruction offset back into a line and column.

```sh
octavian --dump=bytecode subtotal.js
```

Look for `Mul` in the first function and a call in the outer one. The dump prints the child before its parent. The VM checks the records before publishing them for execution. For example, a branch must land at an instruction boundary and a register operand must fit the frame. The verifier also runs on [cached bytecode](./snapshots.md).

## What gets hot

**Ray** interprets bytecode. A call creates a frame on the agent's VM stack. Its register slots hold tagged values, so a register that holds a small integer on one call can hold an object on the next. At operations such as property reads and calls, feedback records what the program actually did.

A budget counter lets Ray check for hot functions without calling the compiler at every instruction. The loop and `subtotal` have separate counters. When a function becomes a candidate, **Glint** can compile baseline native code from its bytecode. **Helios** uses feedback to optimize, for example by inlining a small callee into a loop. O1 and O2 are two optimization levels of Helios.

The arrows show one possible route. Short scripts can finish in Ray. A compiler can decline a function, and a call can disappear into its caller after inlining.

## Changing tiers inside the loop

Suppose the compiler finishes while the loop is running. Waiting for another call to the script body would miss the rest of this run. **On-stack replacement** (OSR) enters compiled code at a supported point in the loop. The new code starts with the current `i` and `sum`.

The reverse operation is **deoptimization**. Imagine a later call passes an object whose `valueOf` method changes the price. Code specialized for two integers must check its assumptions before using integer multiplication. If a guard fails, a slow path or a return to Ray handles the new case. To return to Ray, the engine reconstructs the live registers and the bytecode position. Repeating an already completed `valueOf` would run user code twice.

## See which path ran

```sh
octavian --dump=tier-stats subtotal.js
octavian --config=ray --dump=tier-stats subtotal.js
```

Both commands should print `84999575 1275`. The counter line goes to standard error. The counts depend on the target, compiler settings and workload.

| Counter | What to look for |
| --- | --- |
| `glint_fns`, `helios_fns` | Functions compiled by each compiler |
| `glint_entries`, `helios_entries` | Entries into generated code |
| `osr_entries` | Transfers into generated code during execution |
| `inlined_calls` | Call sites incorporated into a compiled caller |
| `deopts` | Exits that required reconstructed execution state |

A compiled function can have zero direct entries. Look at OSR and inlining before concluding that compilation made no difference. In the Ray run, the native tier counters should stay at zero.

## Find the code

| Question | Start here |
| --- | --- |
| How does the host pick a parser and publish code? | [Script evaluation](../engine/exec/runtime/script.mk) |
| What do the compilers receive? | [Lumen records](../engine/front/lumen) and the [verifier](../engine/front/lumen/verify) |
| What happens when a counter reaches zero? | [Tier policy](../engine/jit/tier/policy.mk) |
| How does native code return to the VM? | [JIT entry and resume](../engine/exec/runtime/enter_jit.mk) |
| What keeps the registers alive during collection? | [How collection works](./memory.md) |

Regular expressions and WebAssembly have their own compilation paths. The JavaScript diagram describes the caller when it invokes a Wasm export or runs a regular expression.
