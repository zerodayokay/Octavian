// Smoke (L-361): indexOf, at and toUpperCase.
// expect-exit: 0
// expect-stdout: 2 c HI
print("" + "hello".indexOf("l") + " " + "abc".at(-1) + " " + "Hi".toUpperCase());
