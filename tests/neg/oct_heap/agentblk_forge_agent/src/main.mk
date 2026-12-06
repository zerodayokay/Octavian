import oct_heap.cx
import oct_heap.trusted

/// The agent's views are minted only by `AgentBlock.Split` (K4): safe code cannot pair its own Cx with another
/// agent's poke record (forge_agent; L-352; E0204).
export ForgeAgent(c: mut cx.Cx, p: &trusted.Poke, t: mut trusted.AgentTail, sh: &trusted.PokeCounts): trusted.Agent from c, p, t, sh {
    return trusted.Agent(c: c, p: p, t: t, sh: sh)
}
