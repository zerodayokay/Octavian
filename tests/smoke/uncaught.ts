// Why: A custom stack getter must not hide the actual throw site from the shell.
// What: An uncaught TypeError with an untrusted own stack accessor.
// How: Require the throwing file and exact location, with no getter output.
// expect-exit: 1
// expect-stderr-contains: at read (tests/smoke/uncaught.ts:7:12)
function read(row: unknown) {
    return row.id;
}
try { read(null); } catch (error) {
    Object.defineProperty(error, "stack", { get() { print("unexpected"); } });
    throw error;
}
