# Modules and TypeScript

The shell loads files by path. Include the extension and spell a relative import from the directory of the **importer**, even when you run the entry point from somewhere else.

## Pick the entry mode

| File name | Default mode | Syntax |
| --- | --- | --- |
| `.js` or an unrecognized extension | Script | JavaScript |
| `.mjs` | Module | JavaScript |
| `.ts`, `.cts` | Script | TypeScript |
| `.mts` | Module | TypeScript |
| `.jsx`, `.tsx` | Script | JSX or TSX |
| `.mjsx`, `.mtsx` | Module | JSX or TSX |

The shell compares these extensions without regard to ASCII case. Use `--module` to run inline code or a script file as a module. Files loaded by an import are modules even if their extension normally selects script mode.

```sh
octavian --module -e 'const answer = await Promise.resolve(42); print(answer)'
```

The result is `42`. The shell drains the job queue before it exits. If the entry module still waits on a top-level `await` after the queue empties, the shell reports an unfinished evaluation and exits with status 1. An embedding can drive additional events through [host hooks](./host.md).

## Load a typed module twice

Keep `bill.ts` from [your first program](./start.md) and save this as `verify.mts` beside it.

<!-- example: verify.mts -->
```ts
import type { Line } from "./bill.ts"
import { total } from "./bill.ts"

const lines: Line[] = [{ cents: 75, quantity: 4 }]
const again = await import("./subdir/../bill.ts")
print(total === again.total, again.total(lines))
```

Run `octavian verify.mts`. The expected line is `true 300`. Both paths normalize to the same file, so the second import returns the existing function. The type-only import contributes no runtime binding.

An import that fails during evaluation retains its original exception. Retrying it in the same graph doesn't run the failing module a second time.

## Read configuration as JSON

Create `settings.json`.

<!-- example: settings.json -->
```json
{ "currency": "GEL", "fractionDigits": 2 }
```

Save this as `settings.mjs` and run `octavian settings.mjs`.

<!-- example: settings.mjs -->
```js
import settings from "./settings.json" with { type: "json" }
print(settings.currency, settings.fractionDigits)
```

The default export is the parsed value. The program prints `GEL 2`.

## Understand the path in an error

`import.meta.url` contains an absolute file URL. Spaces, percent signs and URL delimiters in a filename are escaped. A local `file:///` URL can be passed back to `import()`. A relative command-line path can still appear as a short name in stack traces.

The filesystem loader doesn't search a package registry or a dependency directory. A bare name is a path. An embedder that wants package lookup, a virtual filesystem or restricted access supplies a [module resolver and loader](./host.md).

## Supply a JSX factory

The default transform calls `React.createElement`. You supply that binding. This small `tag.tsx` example builds a string without any packages.

<!-- example: tag.tsx -->
```tsx
const React = {
  createElement(tag: string, props: unknown, ...children: string[]) {
    return "<" + tag + ">" + children.join("") + "</" + tag + ">"
  }
}

const label: string = "Tea"
print(<strong>{label}</strong>)
```

`octavian tag.tsx` prints `<strong>Tea</strong>`. This factory illustrates the call signature. It doesn't escape user input or implement a DOM.
