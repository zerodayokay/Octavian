// Why: A syntax error must reject the whole input before any side effects.
// What: A string-valued enum cannot infer the following member.
// How: Check the parse exit code and require empty standard output.
// expect-exit: 3
// expect-stderr-contains: SyntaxError: Unexpected token (tests/smoke/enum_error.ts:7:30)
print("unreachable");
enum Status { Sent = "sent", Delivered }
