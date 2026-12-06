// Smoke (L-361, debt tracker): assigning to a top-level const throws a TypeError (16.1.7, 9.1.1.1.5).
// expect-exit: 0
// expect-stdout: true
const c = 1;
try { c = 2; } catch (e) { print(e instanceof TypeError); }
