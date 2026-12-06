import oct_front.lumen
import oct_front.lumen.verify
import oct_heap.trusted

struct NoKids {
    unused: u8
}

impl verify.ChildCaptures for NoKids {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        return none
    }
}

/// VerifyAndPublish takes the table's VerifyCap: the call without it, which a holder of the table alone could make,
/// does not compile (LB7, E0304).
export Publish(v: mut verify.Verifier, a: &Arena, ct: &trusted.CodeTable, fn_index: u32, limits: &verify.Limits): bool {
    kids := NoKids(unused: 0)
    verify.VerifyAndPublish(v, a, ct.States(), fn_index, limits, &kids) else {
        return false
    }
    return true
}
