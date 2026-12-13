// Why: An imported module must identify the failing source after path normalization.
// What: Runtime throws, malformed input and a missing file in dynamic imports.
// How: Check both the parent and child frames and the rejection messages.
// expect-exit: 0
// expect-args: --timeout=15000
// expect-stdout: module diagnostics ok
import {run} from "./fixtures/../fixtures/named.mts";
import {run as other} from "./fixtures/named.mts";
if (run !== other) throw Error("aliased import");
let caught;
try { run(); } catch (error) { caught = error; }
$262.gc();
if (!caught.stack.includes("at run (tests/smoke/fixtures/named.mts:3:11)") ||
    !caught.stack.includes("at <module> (tests/smoke/module_locations.mjs:11:7)")) throw Error(caught.stack);
async function failure(path, message) {
    try { await import(path); }
    catch (error) {
        if (error instanceof SyntaxError && error.message.includes(message)) return;
        throw error;
    }
    throw Error("import unexpectedly succeeded");
}
await failure("./fixtures/unterminated.mts", "Unterminated string literal (tests/smoke/fixtures/unterminated.mts:2:20)");
await failure("./fixtures/missing-file.mts", "Cannot read imported module file 'tests/smoke/fixtures/missing-file.mts'");
print("module diagnostics ok");
