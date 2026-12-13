# Command line

```text
octavian [options] [--] file [args...]
octavian [options] -e <code> [-- args...]
```

With no arguments, `octavian` prints help. A program runs once. The shell checks for queued jobs after the entry returns, then exits. Use `print` to write a result.

## Source and arguments

| Option | Effect |
| --- | --- |
| `-e <code>`, `--eval <code>`, `--eval=<code>` | Evaluate one inline source named `<eval>`. |
| `--module` | Treat the entry as an ES module. Allows imports and top-level `await`. |
| `--` | End option parsing. Before a file, it lets you use a name starting with `-`. With `-e`, it starts the argument list. |
| `-h`, `--help` | Show the options available in this binary. |
| `--version` | Print the Octavian version, Mk commit and Mk build stamp. |

Pass flags **before the file**. The shell copies everything after the file into `scriptArgs`, including arguments that look like flags. Each value is a string.

```sh
octavian -e 'print(scriptArgs.join(","))' -- alpha beta
octavian --module -e 'print(typeof this, await Promise.resolve(42))'
```

These commands print `alpha,beta` and `undefined 42`. Use the [file extension table](./modules.md#pick-the-entry-mode) to choose between JavaScript, TypeScript and JSX.

## Output

Use `print(1, 2)` for a line of program output. The shell separates the arguments with spaces and appends a newline. A conversion can run JavaScript. If it throws, Octavian discards the unfinished line.

| Call | Destination |
| --- | --- |
| `console.log`, `console.info`, `console.debug` | Standard output |
| `console.warn`, `console.error` | Standard error |
| `console.assert(test, ...args)` | Standard error when `test` is falsy. Execution continues. |

The console accepts symbols. It converts other arguments to strings without expanding format specifiers. To print the contents of a plain object, try `console.log(JSON.stringify(order))`. These six methods are the shell's console surface. An Mk host can opt in with `Inside.InstallConsole`, read `OutputText` and `DiagnosticText`, then call `ClearOutput` to clear both buffers.

## Execution limits

| Option | Effect |
| --- | --- |
| `--timeout=<ms>`, `--deadline=<ms>` | Set the watchdog budget for execution. Both take unsigned 32-bit millisecond counts. Zero disables that limit. If both are positive, the smaller one wins. |
| `--nursery=<blocks>` | Fix the young generation at 8 through 512 blocks of 32 KiB each. Omit this flag for adaptive sizing. |
| `--seed=<n>` | Supply an unsigned 64-bit decimal seed for internal hash and scheduling choices. External inputs and clock reads can still vary. |
| `--lockdown` | Run in Ray with no executable code allocation. See [security boundaries](./security.md). |
| `--spectre-index-mask` | Request index masking after bounds checks in generated array access code. |
| `--mutex-policy=barging`, `--mutex-policy=fifo` | Select the wake policy for contended `Atomics.Mutex` operations. |

```sh
octavian --deadline=100 -e 'for (;;) {}'
```

The watchdog terminates this script with status 4. It acts at execution checkpoints. Use an outer process deadline if you also need to limit startup, file reads, debugger waits or a host call.

## Tier selection

Use `--config=<name>` or `--config <name>` to select one policy.

| Name | Policy |
| --- | --- |
| `default` | Let the engine decide when to compile. |
| `ray` | Stay in the interpreter. |
| `lockdown` | Interpreter with code memory disabled. |
| `glint-first` | Request the baseline compiler early. |
| `helios-o1-forced` | Request Helios optimization level 1. |
| `helios-o2-forced` | Request Helios optimization level 2. |
| `flags-on` | Enable all proposals listed below. |

`--tiers=<list>` overrides the tier policy. Separate names with commas. `ray` alone selects the interpreter. `glint`, `helios-o1` or `helios-o2` on its own selects the corresponding explicit mode. Adding `ray` to one of those names leaves that selection in place. A list containing `helios-o1` without `helios-o2` selects level 1. Mixing `helios-o2` with another compiler selects the default policy.

The requested compiler can decline a function. Read [the execution counters](#diagnostics) to check what ran.

## Experimental syntax

`--proposals=<list>` enables a comma-separated subset of the following names. Spelling and case matter.

```text
ShadowRealm
decorators
source-phase-imports
source-phase-imports-module-source
import-defer
import-text
nonextensible-applies-to-private
await-dictionary
```

`--experimental-structs` enables shared struct declarations separately. Syntax and behavior can change between pre-alpha builds.

## Diagnostics

| Option | Effect |
| --- | --- |
| `--dump=bytecode` | Print the entry's disassembly to standard output before evaluation. |
| `--dump=tier-stats` | Print tier, cache, regular expression and deoptimization counters to standard error after the run. |
| `--inspect[=[host:]port]` | Wait for a debugger connection and run. Defaults to `127.0.0.1:9229`. |
| `--inspect-brk[=[host:]port]` | Wait for the client to start execution and request a pause on entry. |
| `--crash-record=<file>` | Open a destination for fatal engine reports. Ordinary JavaScript exceptions go to standard error. |
| `--test262` | Serve the conformance runner's protocol on standard input and output. Takes no script. |

See [Debug a script](./debugging.md) for a breakpoint walkthrough and [Build and test](./building.md) for the separate checking binary.

## Exit status

| Status | Meaning |
| ---: | --- |
| 0 | Successful completion, help or version output |
| 1 | Uncaught exception, resolution error, unfinished entry module or refused execution |
| 2 | Invalid invocation, unreadable file or setup failure |
| 3 | Parse error in the entry |
| 4 | Execution terminated |
| 70 | Internal check failed in a checking build |

Check the status in PowerShell with `$LASTEXITCODE` or in a POSIX shell with `echo $?`. An error in an imported file can reach the entry during resolution. Read the diagnostic as well as the exit status.
