// Smoke (L-361): an uncaught Error exits 1 and is reported on stderr.
// expect-exit: 1
// expect-stderr-contains: Error: x
throw new Error("x");
