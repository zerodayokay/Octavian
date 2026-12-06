// Smoke (L-361): an early SyntaxError exits with TL2 status 3 (cmd/octavian/shell/shell.mk ExitStatus.Syntax).
// expect-exit: 3
// expect-stderr-contains: SyntaxError
let x = ;
