import octavian

BadBlockingLocal(x: octavian.Local[octavian.ObjTag]): i32 {
    _ = x
    return 1
}

gen octavian.BindBlocking(BadBlockingLocal)

Main(): i32 {
    return 0
}
