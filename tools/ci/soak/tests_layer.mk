// Why: verifies the oct_tool_ci.soak layer-witness entry compiles and reports positive workspace depth.
// What: unit test checking Layer() returns a positive integer.
// How: invokes Layer() directly inside a standard Mk test block.

test "oct_tool_ci.soak layer witness" () {
    Assert(Layer() > 0)
}
