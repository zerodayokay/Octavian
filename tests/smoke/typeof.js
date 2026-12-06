// Smoke (L-361): typeof on each kind of value.
// expect-exit: 0
// expect-stdout: number string undefined object function
print(typeof 1 + " " + typeof "s" + " " + typeof undefined + " " + typeof {} + " " + typeof function () {});
