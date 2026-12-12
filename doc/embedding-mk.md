# Embed Octavian in Mk

A script returns an object. You want to keep it while other JavaScript runs and read a property later. A collection can move the object between those two steps.

This host pins an order, requests a collection and reads the price and quantity from the live object. It prints `1275`, the same total as [the shell example](./start.md).

## Create the package

Start in an Octavian checkout with [the pinned Mk compiler](./building.md). Create `examples/order/pkg.mk`. The path in `pkg.Dep` is relative to this file.

<!-- example: pkg.mk -->
```mk
const Package = pkg.Package(
    name: "order_host",
    deps: [pkg.Dep(name: "octavian", path: "../../engine/api")],
    bins: [pkg.Bin(name: "order_host", root: "main", subsystem: "console")],
    mk: "0.11",
)
```

Save the following as `examples/order/main/main.mk`.

<!-- example: main/main.mk -->
```mk
import octavian
import std.proc

view struct Order {
    arena: &Arena
    total: i32
    ok: bool
}

Price(w: mut octavian.Inside, order: mut Order) {
    obj := w.Eval("order.js", "({ cents: 425, qty: 3 })") else { return }
    pin := w.PinValue(obj) else { return }
    defer { _ = w.ReleasePin(pin) }

    w.RequestFullCollection()
    w.MicrotaskCheckpoint() else { return }
    cents := w.GetPropertyNamed(w.PinnedValue(pin), "cents") else { return }
    unit := w.ToInt32Val(cents) else { return }
    qty := w.GetPropertyNamed(w.PinnedValue(pin), "qty") else { return }
    count := w.ToInt32Val(qty) else { return }
    order.total = unit * count
    order.ok = true
}

Host(e: mut octavian.Engine, sc: &Scope, order: mut Order into sc) {
    a := order.arena
    var cl := e.NewCluster(a, octavian.ClusterOptions.Default()) else { return }
    _ = cl.Enter(&*e, a, none, order, Price) else { order.ok = false }
    cl.Close(e)
}

/// Run one order and print its total in cents.
export Main(sys: &System) {
    var order := Order(arena: sys.arena, total: 0, ok: false)
    octavian.Run[mut Order](sys.arena, sys.io, octavian.Options.Default(), mut order, Host) else { proc.Exit(1) }
    if !order.ok { proc.Exit(1) }
    sys.Print("{total}\n", (total: order.total)) else { proc.Exit(1) }
}
```

Build from the root of the Octavian checkout.

```sh
mk build -j 4 --release ./examples/order
```

Run `./order_host` on Linux or `.\order_host.exe` in PowerShell. A successful run prints `1275` and exits with status zero. This example only prices the small fixed order above. Check the range of each input and the product before using it with real data.

## Follow the lifetime of an order

1. `Run` starts the engine and calls `Host`. The system supplies the arena and I/O. An engine owns its registry and watchdog.
2. `NewCluster` sets up the cluster. `Enter` gives `Price` exclusive access to an agent through `Inside`. `Close` releases the cluster even if entry failed.
3. `Eval` returns a value word. `PinValue` records a strong reference in the agent's root table. Only the pin survives the next call as a reliable way to find the object.
4. `PinnedValue` reads the current word from the table. Reading `cents` or converting it to an integer can itself call JavaScript. That's why the code reads the pin again for `qty`.
5. The deferred `ReleasePin` runs when `Price` returns, including the early returns on error. Only the integer crosses back to `Host`.

Keep a pin on its own agent. `ReplacePinnedValue` updates a live slot. After release, reads through that handle yield `undefined` and writes and second releases fail. The [pin tests](../engine/api/tests_host_pins.mk) also exercise slot reuse.

## Handle a failed call

The example exits on the first error. A long-running host can distinguish a parse error, an uncaught exception and termination with `octavian.FailureOf(err)`. For a throw, use `TakeException` to take the pending value or `TakeExceptionReport` to format it in a host arena. Taking the exception clears the pending state. Termination ends the turn.

If your script imports another file or schedules a promise, the host has more work to do. See [modules, jobs and deadlines](./host.md) and the [implementation of Inside](../engine/api/inside.mk).
