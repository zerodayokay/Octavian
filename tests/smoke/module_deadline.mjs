// Why: Time limits must still stop code after the loader links imports.
// What: The shorter deadline wins over a longer timeout during a module body.
// How: Check a live import, loop, and require the watchdog exit status.
// expect-args: --timeout=60000 --deadline=200
// expect-exit: 4
import {run} from "./fixtures/named.mts";
if (typeof run !== "function") throw new Error("missing module");
for (;;) {}
