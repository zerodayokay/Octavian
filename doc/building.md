# Build and test

Use the [Mk 0.11.1 release](https://github.com/zerodayokay/Mk-Lang/releases/tag/v0.11.1) for x86-64 Windows or Linux. It includes the matching LLVM tools and Mk kits. Run `mk version` and compare the commit and the build ID with [MK_VERSION](../MK_VERSION). Use `build_linux` for Linux and `build` for Windows.

Run commands from the Octavian checkout. The examples below use a POSIX shell. On Windows use `python`, add `.exe` to binary names and use `.\tools\mk.ps1` in place of `mk` if you installed a private copy under the pinned path.

## Get a working shell

```sh
git clone https://github.com/zerodayokay/Octavian.git
cd Octavian
mk build -j 4 --release --bin octavian ./cmd/octavian
./octavian --version
./octavian -e 'print(6 * 7)'
```

You should see `42` after the version line. Add `--bin octavian` when you only want the shipping shell. Without that selector the package also builds `octavian_check` for stress tests and `octavian_fuzz` for replaying generated inputs.

## Change one component

Start with the smallest package that reproduces the problem. For a built-in, try the following.

```sh
mk check -j 4 ./engine/exec
mk test -j 4 --backend=native ./engine/exec
```

| If the symptom is… | Look first in… |
| --- | --- |
| A file won't parse, or a line points to the wrong expression | [Prism and Lumen](../engine/front) |
| Wrong property descriptors, elements or string representation | [Object model](../engine/object) |
| A built-in, interpreter operation, module or job gives the wrong result | [Execution](../engine/exec) |
| The result changes after a function gets hot | [JIT compilers](../engine/jit) and [tier diagnostics](./cli.md#diagnostics) |
| Data disappears after a collection | [Heap](../engine/heap), [collection](./memory.md) and the caller's roots |
| A host handle, module hook or snapshot is wrong | [Mk API](../engine/api) or [C bridge](../engine/capi) |
| A flag or breakpoint is ignored | [Shell](../cmd/octavian) or [inspector](../engine/inspector) |

In PowerShell 7 the quick gate builds and runs the selected packages, checks the perimeter and runs the smoke suite. `-All` also runs the full linter.

```powershell
.\tools\quick-gate.ps1 -Jobs 4 -Members ./engine/exec -Fast
.\tools\quick-gate.ps1 -Jobs 4 -Members ./engine/exec,./engine/heap -All
```

## Catch a regression

Keep a short program that reproduces the failure. Put a CLI case in [tests/smoke](../tests/smoke/manifest.txt) and add its filename to the manifest. The leading comment block specifies `expect-exit`, one `expect-stdout` per line and, if necessary, `expect-args` or `expect-stderr-contains`. Both streams must otherwise be empty. Imported files belong under `tests/smoke/fixtures/`.

```sh
mk build -j 4 ./cmd/octavian
python3 -I -X utf8 tests/smoke/run.py ./octavian
python3 -I -X utf8 tests/smoke/run.py ./octavian_check --config=ray --timeout=90
python3 -I -X utf8 tests/smoke/run.py ./octavian --config=helios-o2-forced --timeout=90
```

For a suspected root bug, try the checking shell with `--nursery=8 --stress=gc-every-n`. For a language change, run the [Test262 comparison](./conformance.md#reproduce-the-run). Use the [measurement guide](./measurement-guide.md) to check a change in speed or memory use.

## Before merging

```sh
mk fmt --check engine
mk fmt --check cmd
mk fmt --check tools
mk check -j 4 --all-targets ./...
mk build -j 4 ./tools/perimeter
mk build -j 4 ./tools/lint
mk build -j 4 ./tools/helios_rules
./oct_perimeter
./oct_lint
./oct_helios_rules --check
```

To check algorithm names against the specification as well, pass `--spec /path/to/ecma262/spec.html` to `oct_lint`. [tools/spec.version](../tools/spec.version) records the revision. The linter reports whether it found the reference text.

Run the relevant package tests and the checks that exercise the boundary you changed.

| Change | Verification |
| --- | --- |
| C interface | Build `./engine/capi`, `./tools/capi` and `./tools/abitest`. Run `oct_header check` and `oct_abitest` on Windows with Clang available. |
| Agent synchronization or collection | Build `./tools/protosim` and run `oct_protosim sim`. See the [Linux protocol checks](../tools/models/README.md) for the combined model and simulation report. |
| Decoder, input parser or heap layout | Run [perimeter and replay checks](./security.md#check-a-source-build). |
| TypeScript or JSX | Build `./tools/tsconf` and run `oct_tsconf`. |
| Package layout | Change [the layout generator](../tools/workspace/layout.py) and check its output against the manifests. |

The [CI workflow](../.github/workflows/ci.yml) lists the platform-specific commands. The [code style guide](./style.md) covers rooting, generated code and the low-level perimeter.

## Edit the manual

The published site reads Markdown from `doc/`. Write the detailed description there. Link to it from the project README when the change affects someone's first run. The [site configuration](../doc/.vitepress/README.md) lives alongside the chapters.

From `doc/`, use Node.js 22.12 or later and run `npm ci --ignore-scripts`. Use `npm run dev` while writing. Run `npm run check` to typecheck the theme, render the manual and verify links. Use `npm run preview` to inspect the production build at the printed address, including `/Octavian/`.

The [example runner](../tests/docs/run.py) reads marked code blocks directly from this manual and the README. It checks the exit status and output, including intentional failures. To exercise both host examples, install a C11 compiler and run the following.

```sh
mk build -j 4 ./engine/capi
python3 -I -X utf8 tests/docs/run.py ./octavian --mk mk --c
```

With Node.js 22 or later installed, add `--debugger`. The test client connects to a fresh loopback port, sends the [protocol examples](./debugging.md#connect-your-own-client) and checks the paused frame, output, disconnects and timeouts.

For just the shell programs, omit `--mk mk --c`.
