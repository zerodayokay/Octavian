# Embed Octavian in C

This C11 program starts Octavian, runs a script, brings an integer back into C and releases everything it opened. It prints `1275`. You can build it with the files in a [release archive](./install.md).

## Create the host

Save this as `order.c` beside `octavian.h` and the libraries. Use the header and the library from the same archive. This release uses **C ABI 2**. Initialize each options record to zero, set `size` to the full size of the record and pass `OCT_ABI_VERSION` to `oct_engine_new`.

<!-- example: order.c -->
```c
#include <stdio.h>
#include "octavian.h"

static oct_status price(void *ctx, oct_agent *agent) {
    static const char js[] = "const order = { cents: 425, qty: 3 }; order.cents * order.qty";
    oct_scope scope;
    oct_value total;
    oct_status s = oct_scope_open(agent, &scope);
    if (s != OCT_OK) return s;
    s = oct_eval(agent, "order.js", sizeof("order.js") - 1, js, sizeof(js) - 1, &total);
    if (s == OCT_OK) s = oct_to_int32(agent, total, ctx);
    if (s == OCT_OK) s = oct_microtask_checkpoint(agent);
    oct_status closed = oct_scope_close(agent, &scope);
    return s == OCT_OK ? closed : s;
}

int main(void) {
    if (oct_mk_start(NULL) != 0) return 1;
    oct_engine_options options = {
        .size = sizeof(options),
        .abi_version = OCT_ABI_VERSION
    };
    oct_engine *engine = NULL;
    oct_cluster *cluster = NULL;
    oct_agent *agent = NULL;
    int32_t total = 0;
    oct_status s = oct_engine_new(&options, &engine);
    if (s == OCT_OK) s = oct_cluster_new(engine, NULL, &cluster);
    if (s == OCT_OK) s = oct_agent_new(cluster, NULL, &agent);
    if (s == OCT_OK) s = oct_agent_run(agent, price, &total, OCT_NO_TIMEOUT, NULL);

    int failed = s != OCT_OK;
    if (agent && oct_agent_release(agent) != OCT_OK) failed = 1;
    if (cluster && oct_cluster_free(cluster) != OCT_OK) failed = 1;
    if (engine && oct_engine_free(engine) != OCT_OK) failed = 1;
    if (oct_mk_stop() != 0) failed = 1;
    if (failed) return 1;
    printf("%d\n", (int)total);
    return 0;
}
```

Both lengths count bytes and exclude the terminating NUL.

## Compile and run

On x86-64 Linux, keep the versioned library and its `.so` link together. The loader looks for the library beside the executable.

```sh
cc -std=c11 -Wall -Wextra -Werror order.c -L. -loctavianjs -Wl,-rpath,'$ORIGIN' -o order
./order
```

On x86-64 Windows, link against `octavianjs.lib` and keep `octavianjs.dll` beside `order.exe`. This command uses Zig's C compiler with its bundled C headers. Run it in PowerShell.

```powershell
zig cc -target x86_64-windows-gnu -std=c11 -Wall -Wextra -Werror order.c octavianjs.lib -o order.exe
.\order.exe
```

For a static build, define `OCT_STATIC` before including the header. The startup symbols differ. The [Windows harness](../tools/abitest/main/standalone.mk) lists the system libraries used to link `octavianjs_static.lib`.

## Keep a value past a callback

`oct_value` can refer to a local handle. Treat the handle as valid only while its scope is open. Open scopes inside an agent callback and close them in reverse order. To return a local to the enclosing scope, use `oct_scope_escape`.

For a value you need next turn, call `oct_global_new` while the local is valid. In the next callback on that agent, open a new scope and use `oct_global_get` to make a local again. Use `oct_global_free` when finished. A strong global keeps the object alive. A weak global can disappear at collection. A pointer returned by a view function is borrowed. Copy its contents if you need them across a call that can allocate or detach the buffer.

## Decide what to do with a status

| Status | Next action |
|---|---|
| `OCT_THROWN` | While the scope is open, call `oct_take_exception` and inspect the value. `oct_error_message` can copy the message into a host buffer. |
| `OCT_TIMEOUT` | Keep the ticket and the callback context alive. See [when to wait or detach](./host.md#stop-a-run). |
| `OCT_TERMINATED` | Finish cleanup and release the agent. |
| `OCT_BUSY` | Finish the outstanding operation before retrying. |
| `OCT_VERSION` | Check the library, header, struct sizes and any supplied snapshot. |
| `OCT_NOT_INSIDE` | Move the operation into a callback on the owning agent. |
| `OCT_CLOSED` or `OCT_WRONG_AGENT` | Discard the stale handle or use the agent that created it. |

The C bridge hosts one active engine, cluster and entered agent at a time. A program that needs several independent agents can use the [Mk host API](./embedding-mk.md). See the [generated header](../engine/capi/octavian.h) for every signature and the [C tests](../tools/abitest/c/abitest_host.h) for native classes, snapshot restore, interrupts and profiler output.
