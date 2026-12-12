# Call WebAssembly from JavaScript

Use `WebAssembly.compile` to turn bytes into a reusable module. Each call to `WebAssembly.instantiate` with that module gives you a separate instance with its own exports.

## Multiply two integers

This module exports a function named `price`. Its two parameters and its return value are 32-bit integers.

```text
(module
  (func (export "price") (param i32 i32) (result i32)
    local.get 0
    local.get 1
    i32.mul))
```

Save the binary form below as `multiply.mjs`. The bytes are included so you can run the example without a separate Wasm assembler or a file-reading API.

<!-- example: multiply.mjs -->
```js
const bytes = new Uint8Array([
  0, 97, 115, 109, 1, 0, 0, 0,
  1, 7, 1, 96, 2, 127, 127, 1, 127,
  3, 2, 1, 0,
  7, 9, 1, 5, 112, 114, 105, 99, 101, 0, 0,
  10, 9, 1, 7, 0, 32, 0, 32, 1, 108, 11
])

if (!WebAssembly.validate(bytes)) throw new Error("Invalid Wasm")
const module = await WebAssembly.compile(bytes)
const instance = await WebAssembly.instantiate(module)
const { price } = instance.exports

print(price(425, 3))
print(price(0x7fffffff, 2))
```

Run `octavian multiply.mjs`.

```text
1275
-2
```

The second line shows the wraparound of `i32.mul`. If you use this kind of function for prices, check the range before multiplication.

## Read memory after growth

A view on an ordinary Wasm memory buffer can become detached after the memory grows. Get the current buffer from the memory object before reading again.

<!-- example: memory.js -->
```js
const memory = new WebAssembly.Memory({ initial: 1, maximum: 2 })
const old = new Uint8Array(memory.buffer)
old[0] = 42
memory.grow(1)
const current = new Uint8Array(memory.buffer)
print(old.byteLength, current[0])
```

Save this as `memory.js`. `octavian memory.js` prints `0 42`. The first view lost its buffer, but the byte stored before growth survived.

The shell's [filesystem loader](./modules.md) reads source files and JSON. Supply Wasm bytes through the JavaScript API shown here or from your host. A bare `import "./file.wasm"` doesn't instantiate the module.
