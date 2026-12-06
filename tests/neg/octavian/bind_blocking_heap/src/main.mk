import octavian

BadBlockingHeap(h: &octavian.Heap): i32 {
    _ = h
    return 1
}

gen octavian.BindBlocking(BadBlockingHeap)

Main(): i32 {
    return 0
}
