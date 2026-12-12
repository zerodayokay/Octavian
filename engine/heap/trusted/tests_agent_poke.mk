// Why: AgentPoke tokens must strictly pair only with their own block's Cx and enforce safe view lending, stack-limit setup, and poke counting.
// What: unit tests covering AgentPoke.Pairs, StartStackLimit, LendAgent, duplicate token takes, and RaiseForTest counting.
// How: constructs multiple agent blocks and an unblocked Cx to assert cross-block rejection and exact poke-count conservation.

import cx
import oct_base.sync

// Poke token tests: address check pairing a Cx with its block's record, lending views from a
// checked pair, the limits' start, and the counted test raise.

// A real limit distinct from the poked value and from zero.
const PairLimit: u64 = 0x0000_7FFF_0000_2000

// Lends the views from `c` and `ap` and writes through them (the Cx's realm, the tail's sticky bit); false when the
// pair is refused or the lent views are not `ap`'s block's.
LendAndMark(c: mut cx.Cx, ap: AgentPoke): bool {
    var lent := LendAgent(c, ap) else {
        return false
    }
    lent.CxMut().realm = 0x5151
    lent.TailMut().MarkTerminated()
    return ap.Pairs(lent.Cx()) && !lent.Pending()
}

test "agent poke: a token pairs only its own block's Cx, never another block's or a Cx outside any block (L-390)" {
    var a := AgentBlock.NewUnpublished().Must()
    var b := AgentBlock.NewUnpublished().Must()
    var va := a.Split()
    var vb := b.Split()
    ta := va.AgentPoke()
    tb := vb.AgentPoke()
    zero := cx.NewCx()
    Assert(ta.Pairs(va.Cx()) && tb.Pairs(vb.Cx()))
    Assert(!ta.Pairs(vb.Cx()) && !tb.Pairs(va.Cx()) && !ta.Pairs(&zero))
    Assert(a.Free() == 0)
    Assert(b.Free() == 0)
}

test "agent poke: the limits' start writes a matching pair's words and refuses a forged one, writing nothing" {
    var a := AgentBlock.NewUnpublished().Must()
    var b := AgentBlock.NewUnpublished().Must()
    var va := a.Split()
    var vb := b.Split()
    ta := va.AgentPoke()
    Assert(!StartStackLimit(vb.CxMut(), ta, PairLimit))
    Assert(vb.Cx().stack_limit == 0 && vb.NativeLimit() == 0 && va.NativeLimit() == 0)
    var zero := cx.NewCx()
    Assert(!StartStackLimit(mut zero, ta, PairLimit) && zero.stack_limit == 0 && va.NativeLimit() == 0)
    Assert(StartStackLimit(va.CxMut(), ta, PairLimit))
    Assert(va.Cx().stack_limit == PairLimit && va.NativeLimit() == PairLimit)
    Assert(a.Free() == 0)
    Assert(b.Free() == 0)
}

test "agent poke: a matching pair lends the block's views, a forged pair is refused (Q3, K7)" {
    var a := AgentBlock.NewUnpublished().Must()
    var b := AgentBlock.NewUnpublished().Must()
    var va := a.Split()
    var vb := b.Split()
    ta := va.AgentPoke()
    Assert(LendAgent(vb.CxMut(), ta).IsNone())
    var zero := cx.NewCx()
    Assert(LendAgent(mut zero, ta).IsNone())
    Assert(LendAndMark(va.CxMut(), ta))
    Assert(va.Cx().realm == 0x5151 && va.Tail().Terminated() && !vb.Tail().Terminated())
    Assert(a.Free() == 0)
    Assert(b.Free() == 0)
}

// Takes the pending bits through views lent from `c` and `ap`; 0 when the pair is refused.
TakeThrough[S: sync.Sync](s: mut S, c: mut cx.Cx, ap: AgentPoke): u32 {
    lent := LendAgent(c, ap) else {
        return 0
    }
    return lent.Take(mut *s)
}

test "agent poke: two tokens of one block take a raised bit once, counted once (review F4)" {
    var a := AgentBlock.NewUnpublished().Must()
    var va := a.Split()
    va.SetStackLimit(PairLimit)
    va.CountPokes()
    first := va.AgentPoke()
    second := va.AgentPoke()
    var s := sync.EngineSync.New()
    zero := cx.NewCx()
    Assert(!first.TermTaken(va.Cx()))
    Assert(first.RaiseForTest(mut s, 0x1) == 0x1 && second.Has(0x1))
    Assert(!second.TermTaken(va.Cx()))
    Assert(TakeThrough(mut s, va.CxMut(), second) == 0x1)
    Assert(first.TermTaken(va.Cx()) && !second.TermTaken(&zero))
    Assert(TakeThrough(mut s, va.CxMut(), first) == 0 && !first.Pending() && !second.Pending())
    Assert(second.TermTaken(va.Cx()))
    (raised, handled) := va.Counts().Totals()
    Assert(raised == 1 && handled == 1 && va.NativeLimit() == PairLimit)
    Assert(a.Free() == 0)
}

test "agent poke: the test raise follows the poke protocol and is counted, so handled never exceeds raised (Q4)" {
    var a := AgentBlock.NewUnpublished().Must()
    var va := a.Split()
    va.SetStackLimit(PairLimit)
    va.CountPokes()
    ta := va.AgentPoke()
    var s := sync.EngineSync.New()
    Assert(!ta.Pending() && !ta.Has(0x1))
    Assert(ta.RaiseForTest(mut s, 0x1) == 0x1 && ta.RaiseForTest(mut s, 0x1) == 0)
    Assert(ta.Pending() && ta.Has(0x1) && !ta.Has(0x2) && va.NativeLimit() == PokedNativeLimit)
    Assert(va.Take(mut s) == 0x1 && !ta.Pending() && va.NativeLimit() == PairLimit)
    (raised, handled) := va.Counts().Totals()
    Assert(raised == 1 && handled == 1 && va.Counts().RaisedOf(0) == 1)
    Assert(a.Free() == 0)
}
