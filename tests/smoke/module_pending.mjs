// Why: An unfinished top-level await must not look like a successful script.
// What: A completed job followed by a dependency that cannot settle.
// How: The shell has no other events to deliver when the queue empties.
// expect-exit: 1
// expect-stdout: started
// expect-stderr-contains: top-level await did not settle
await Promise.resolve();
print("started");
await new Promise(() => {});
print("finished");
