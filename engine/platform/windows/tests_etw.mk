// Why: Verifies Windows ETW provider registration, method load/unload event writing, and argument clamping.
// What: Two `test` blocks covering register/write/unregister round-trips and invalid-argument or NUL-containing method names.
// How: Registers the live ETW provider handle, writes load/unload events, and checks `-1` rejections on zero handles, addresses, or sizes.

test "L8-18 windows ETW provider register write and unregister roundtrip" {
    Assert(EtwProviderGuidStr == "{4F435441-5649-414E-974A-495445545731}")
    reg := EtwRegister(0)
    Assert(reg.ok && reg.handle != 0 && reg.os_err == 0)
    defer {
        Assert(EtwUnregister(reg.handle))
    }
    Assert(EtwWriteMethod(reg.handle, true, 0x1000_0000, 128, 7, "fold36") == 0)
    Assert(EtwWriteMethod(reg.handle, false, 0x1000_0000, 128, 7, "fold36") == 0)
}

test "L8-18 windows ETW wrappers refuse invalid arguments and clamp long or NUL names (G1)" {
    Assert(EtwWriteMethod(0, true, 0x1000_0000, 64, 1, "bad") == -1)
    Assert(EtwWriteMethod(1, true, 0, 64, 1, "bad") == -1)
    Assert(EtwWriteMethod(1, true, 0x1000_0000, 0, 1, "bad") == -1)
    Assert(!EtwUnregister(0))

    reg := EtwRegister(0)
    Assert(reg.ok && reg.handle != 0)
    defer {
        Assert(EtwUnregister(reg.handle))
    }
    // Embedded NUL stops cleanly and empty/overlong names never fail or panic.
    Assert(EtwWriteMethod(reg.handle, true, 0x2000_0000, 64, 2, "") == 0)
    Assert(EtwWriteMethod(reg.handle, true, 0x2000_0000, 64, 3, "a\x00b") == 0)
    long_name := "fn_0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
    Assert(EtwWriteMethod(reg.handle, false, 0x2000_0000, 64, 4, long_name) == 0)
}
