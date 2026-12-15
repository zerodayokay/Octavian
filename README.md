<p align="center">
  <a href="https://zerodayokay.github.io/Octavian/"><img src="doc/assets/octavian-logo.jpg" width="184" height="184" alt="Octavian portrait"></a>
</p>

<h1 align="center">Octavian</h1>

<p align="center">
  A JavaScript, TypeScript and WebAssembly engine written in <a href="https://github.com/zerodayokay/Mk-Lang">Mk</a>.
</p>

<p align="center">
  <strong><a href="https://zerodayokay.github.io/Octavian/">Read the manual</a></strong> &nbsp; · &nbsp;
  <a href="https://github.com/zerodayokay/Octavian/releases/tag/v0.5.1-prealpha.7">Download pre-alpha 7</a> &nbsp; · &nbsp;
  <a href="https://zerodayokay.github.io/Octavian/benchmarks">Compare with V8</a> &nbsp; · &nbsp;
  <a href="CHANGELOG.md">Release notes</a>
</p>

Run a file with the `octavian` shell, or link the engine into a [Mk](https://zerodayokay.github.io/Octavian/embedding-mk) or [C](https://zerodayokay.github.io/Octavian/embedding-c) program. The shell runs TypeScript directly. The host decides how to load modules, schedule work and stop a script.

**0.5.1-prealpha.7** targets x86-64 Windows, x86-64 Linux, and Apple Silicon (aarch64) macOS. The embedding interfaces and cache formats can change. `Intl` is missing, and the shell doesn't provide Node.js APIs. Check [language coverage](https://zerodayokay.github.io/Octavian/conformance) before trying a larger application.

## Run a file

[Install the shell](https://zerodayokay.github.io/Octavian/install) and save this as `receipt.ts`.

<!-- example: receipt.ts -->
```ts
type Line = { cents: number, quantity: number }

function subtotal(line: Line): number {
  return line.cents * line.quantity
}

const cart = [
  { cents: 425, quantity: 3 },
  { cents: 150, quantity: 1 }
]

print(cart.reduce((sum, line) => sum + subtotal(line), 0))
```

```sh
octavian receipt.ts
```

The total is `1425` cents. Try `octavian --dump=bytecode receipt.ts` to see what the compiler made of `subtotal`, or [split the program into modules](https://zerodayokay.github.io/Octavian/start#move-the-calculation-into-a-module).

## Follow the call

The first call can run in Ray, the interpreter. Repeated calls can reach Glint and Helios. The [execution guide](https://zerodayokay.github.io/Octavian/architecture) shows what gets compiled, which values the engine checks and where execution resumes if an assumption fails.

<p align="center">
  <a href="https://zerodayokay.github.io/Octavian/architecture"><img src="doc/assets/execution.svg" alt="Prism parses subtotal, Lumen emits verified bytecode and Ray runs it. Hot code can enter Glint or Helios and return to Ray." width="720"></a>
</p>

## Work with the engine

| I want to… | Start here |
|---|---|
| Import Wasm or diagnose a failing script | [WebAssembly](https://zerodayokay.github.io/Octavian/wasm) · [Debugger](https://zerodayokay.github.io/Octavian/debugging) · [CLI flags](https://zerodayokay.github.io/Octavian/cli) |
| Keep objects alive and load application code | [Collection](https://zerodayokay.github.io/Octavian/memory) · [Jobs and deadlines](https://zerodayokay.github.io/Octavian/host) · [Snapshots](https://zerodayokay.github.io/Octavian/snapshots) |
| Evaluate a release | [Changes since pre-alpha 3](https://zerodayokay.github.io/Octavian/changes) · [Run the benchmarks](https://zerodayokay.github.io/Octavian/measurement-guide) · [Security boundaries](https://zerodayokay.github.io/Octavian/security) |
| Build or contribute | [Build and test](https://zerodayokay.github.io/Octavian/building) · [Contributing](CONTRIBUTING.md) · [Report a security issue](SECURITY.md) |

The [manual](https://zerodayokay.github.io/Octavian/) is published from [`doc/`](doc/README.md). To read the instructions for a specific build, open that directory at its Git tag.

[Apache License 2.0](LICENSE)
