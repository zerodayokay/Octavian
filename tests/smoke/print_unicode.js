// Why: An isolated surrogate must not discard valid lines or whole diagnostics.
// What: Mixed Unicode output before an uncaught error containing a low surrogate.
// How: Compare stdout byte for byte and check the error's message.
// expect-exit: 1
// expect-stdout: before
// expect-stdout: a�b 🌿 � 🌿
// expect-stdout: after
// expect-stderr-contains: Error: bad � code unit
print("before");
print("a\ud800b", "🌿", "\udc00", "\ud83c" + "\udf3f");
print("after");
throw Error("bad " + "\udfff" + " code unit");
