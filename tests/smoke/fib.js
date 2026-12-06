// Smoke (L-361): recursive fib(20).
// expect-exit: 0
// expect-stdout: 6765
function fib(n) {
    return n < 2 ? n : fib(n - 1) + fib(n - 2);
}
print(fib(20));
