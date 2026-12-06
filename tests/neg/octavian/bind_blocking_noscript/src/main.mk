import octavian

BadBlockingNoScript(h: mut octavian.NoScript): i32 {
    _ = h
    return 1
}

gen octavian.BindBlocking(BadBlockingNoScript)

Main(): i32 {
    return 0
}
