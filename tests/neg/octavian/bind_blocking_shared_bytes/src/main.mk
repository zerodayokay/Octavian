import octavian

BadBlockingSharedBytes(b: octavian.SharedBytes): i32 {
    _ = b
    return 1
}

gen octavian.BindBlocking(BadBlockingSharedBytes)

Main(): i32 {
    return 0
}
