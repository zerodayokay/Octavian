// Why: Growing a contiguous list of builders repeatedly copies every
// function's parser state and leaves the old storage in the parse arena.
// What: A dense body index for the duration of a parse.
// How: Only the small page directory grows. The first page grows on
// demand so a one-function script still pays for a short list. Subsequent
// pages allocate their full capacity once, including after a rewind.

// At most 32 builders per contiguous allocation. Body IDs stay dense for
// arrow parameter adoption, deferred JSX references and the frozen AST.
const BodiesPerPage: int = 32

view struct BodyBuilders {
    a: &Arena
    pages: List[List[BodyBuilder]]
    length: int
}

BodyBuilders.New(a: &Arena): BodyBuilders from a {
    return BodyBuilders(a: a, pages: List[List[BodyBuilder]].New(a), length: 0)
}

BodyBuilders.Len(&self): int { return self.length }

BodyBuilders.At(&self, i: int): &BodyBuilder from self {
    return &self.pages.Items()[i / BodiesPerPage].Items()[i % BodiesPerPage]
}

BodyBuilders.AtMut(mut self, i: int): mut BodyBuilder from self {
    return mut self.pages.ItemsMut()[i / BodiesPerPage].ItemsMut()[i % BodiesPerPage]
}

BodyBuilders.Push(mut self, body: BodyBuilder into self): OutOfMemory!void {
    page := self.length / BodiesPerPage
    if page == self.pages.Len() {
        capacity := if page == 0 { 0 } else { BodiesPerPage }
        try self.pages.Push(try List[BodyBuilder].WithCapacity(self.a, capacity))
    }
    try self.pages.ItemsMut()[page].Push(body)
    self.length += 1
}

BodyBuilders.Pop(mut self): ?BodyBuilder {
    if self.length == 0 { return none }
    self.length -= 1
    return self.pages.ItemsMut()[self.length / BodiesPerPage].Pop()
}
