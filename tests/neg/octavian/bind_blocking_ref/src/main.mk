import octavian

BadBlockingRef(x: octavian.Ref[octavian.ObjTag]): i32 {
    _ = x
    return 1
}

gen octavian.BindBlocking(BadBlockingRef)

Main(): i32 {
    return 0
}
