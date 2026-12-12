# Debug a script

An order arrives with a price and no quantity. Use the [`price.js` example](./start.md#read-two-arguments) to see what the shell received.

## Start with the error

Run the script from the directory that contains it. Leave off the last argument.

```sh
octavian price.js 425
```

```text
Uncaught Error: Give a price in cents and a quantity
    at <script> (price.js:3:9)
```

Line 3 creates the error. The cause is one line earlier. `quantity` is `undefined`, so `Number.isSafeInteger` rejects it. Pass both arguments and the script writes `1275` to standard output.

```sh
octavian price.js 425 3
```

The shell writes errors to standard error. It counts lines and columns from one, with columns in UTF-16 code units. In a string like `"🍎"`, the apple takes two columns.

## Stop before the calculation

Run the corrected command with a debugger attached.

```sh
octavian --inspect-brk=127.0.0.1:9229 price.js 425 3
```

The shell prints its WebSocket address and waits. Open `chrome://inspect/#devices` in Chromium, add `127.0.0.1:9229` under **Configure** if needed and select the Octavian target. In **Sources**, set a breakpoint on the last line of `price.js`, then resume.

In the paused frame, evaluate `scriptArgs[0]`. You'll see the string `"425"`. The source calls `map(Number)` before multiplying the values. Resume once more to finish the script. Its output goes to the terminal that started Octavian.

::: warning Keep the debugger local
A connected client can evaluate code. Use a loopback address and a trusted client. There's no login step. Close the session when you're done.
:::

### Connect your own client

Use `--inspect-brk=0` for a free port. Substitute the port from the listening message when making these requests.

| Request | Response |
| --- | --- |
| `GET /json/version` | Octavian version and advertised protocol version |
| `GET /json/list` or `GET /json` | A target with a `webSocketDebuggerUrl` field |

Connect to that WebSocket. The following Chrome DevTools Protocol messages reproduce the breakpoint above. Send each line as its own text frame. Wait for `Debugger.scriptParsed` after enabling the debugger and for the breakpoint reply before resuming.

```jsonl
{"id":1,"method":"Debugger.enable"}
{"id":2,"method":"Debugger.setBreakpointByUrl","params":{"url":"price.js","lineNumber":5,"columnNumber":0}}
{"id":3,"method":"Debugger.resume"}
```

After `Debugger.paused`, use the ID of the first call frame. In this example it is `"0"`.

```jsonl
{"id":4,"method":"Debugger.evaluateOnCallFrame","params":{"callFrameId":"0","expression":"scriptArgs[0]"}}
{"id":5,"method":"Debugger.resume"}
```

The protocol counts lines from zero. The breakpoint at `5` is on line 6 in your editor. The URL must match the one reported by `Debugger.scriptParsed`. If you ran `octavian ./price.js`, include the `./`.

Octavian serves one debugger client per run and implements a subset of the protocol. Set breakpoints in the entry file. Imported modules can execute during linking, and a continuation after `await` runs on the ordinary job queue. You can also inspect a script that uses `debugger` statements with `--inspect`. Both flags wait for a connection.

## Read an instruction

```sh
octavian --dump=bytecode -e 'print(6 * 7)'
```

Look for these three instructions in the output.

```text
4: LdInt d=r4, v=6
7: LdInt d=r5, v=7
10: Mul d=r3, a=r4, b=r5, f=f1
```

The numbers on the left are byte offsets. The first two instructions load integers into registers. `Mul` reads both, writes the product to `r3` and records feedback at site `f1`. The final line of the output is `42` because the dump flag still runs the code.

Follow the [path from bytecode to machine code](./architecture.md) for a longer example, or see the [exit statuses](./cli.md#exit-status) if a command failed in a build script.
