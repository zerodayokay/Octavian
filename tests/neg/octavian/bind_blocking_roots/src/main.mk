import octavian

BadBlockingRoots(sc: &octavian.Roots): i32 {
    _ = sc
    return 1
}

gen octavian.BindBlocking(BadBlockingRoots)

Main(): i32 {
    return 0
}
