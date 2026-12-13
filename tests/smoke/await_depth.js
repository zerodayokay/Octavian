// Why: A catch handler at the depth limit might need more stack to access a global.
// What: The pending RangeError must reach the caller or the awaiting job.
// How: Exercise a lexical write and an accessor read while the stack is still full.
// expect-exit: 0
// expect-stdout: RangeError RangeError
let saved;
Object.defineProperty(globalThis, "readValue", { get() { return 7; } });
function storeAtLimit() {
    try { return storeAtLimit(); }
    catch (error) {
        try { saved = error; return error; }
        catch (writeError) { return writeError; }
    }
}
function readAtLimit() {
    try { return readAtLimit(); }
    catch (error) {
        try { return readValue; }
        catch (readError) { return readError; }
    }
}
(async function () {
    const first = await storeAtLimit();
    const second = await readAtLimit();
    print(first.name, second.name);
})();
