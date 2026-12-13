# Your first program

You'll use the Octavian shell to price a small order. Then you'll move the calculation into a TypeScript module and call it from JavaScript.

You need [Octavian for Windows or Linux](./install.md). A release archive includes everything you need for this exercise.

## Try an expression

Run this in PowerShell or a POSIX shell.

```sh
octavian -e 'print(6 * 7)'
```

You should see `42`. The shell evaluates the source and exits. Use `print` to see a value. An expression on its own produces no terminal output.

## Read two arguments

Save the following as `price.js`.

<!-- example: price.js -->
```js
const [cents, quantity] = scriptArgs.map(Number)
if (![cents, quantity].every(Number.isSafeInteger)) {
  throw new Error("Give a price in cents and a quantity")
}

print(cents * quantity)
```

```sh
octavian price.js 425 3
```

The three items cost `1275` cents. `scriptArgs` contains the arguments **after** the file name, as strings. Run the command again without the quantity. The error points at the line that rejected the input.

## Move the calculation into a module

Create two files in the same directory. Save this one as `bill.ts`.

<!-- example: bill.ts -->
```ts
export type Line = { cents: number, quantity: number }

export function total(lines: Line[]): number {
  return lines.reduce((sum, line) => sum + line.cents * line.quantity, 0)
}
```

Save the caller as `checkout.mjs`.

<!-- example: checkout.mjs -->
```js
import { total } from "./bill.ts"

const lines = [
  { cents: 425, quantity: 3 },
  { cents: 150, quantity: 1 }
]

print(JSON.stringify({ currency: "GEL", cents: total(lines) }))
```

```sh
octavian checkout.mjs
```

```text
{"currency":"GEL","cents":1425}
```

The `.mjs` extension selects module execution. The loader finds `bill.ts` beside the importing file. Octavian erases the type annotations when it compiles the module. Run a type checker separately if you need static diagnostics.

## Where to go next

- [Load another module](./modules.md) for dynamic imports, JSON, TSX and path rules.
- [Call a WebAssembly export](./wasm.md) for the same price calculation with two integers.
- [Read a failing program](./debugging.md) to connect a source line to a bytecode instruction.
- [Embed in Mk](./embedding-mk.md) or [embed in C](./embedding-c.md) to give the engine a host of your own.
