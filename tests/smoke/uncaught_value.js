// Smoke (L-361): an uncaught primitive exits 1 and is reported on stderr.
// expect-exit: 1
// expect-stderr-contains: 42
throw 42;
