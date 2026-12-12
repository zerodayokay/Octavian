// Why: import.meta.url must identify the same file as the module loader,
// including paths with spaces, non-ASCII text and literal URL delimiters.
// What: Absolute file URLs and local file URL imports for FsModuleHost.
// How: Use Mk's path percent-encode set after quoting literal percent
// signs. Decode URL paths once, keeping ordinary import paths literal.

import std.encoding

const FileScheme: str = "file:"
const LocalFilePrefix: str = "file://"
const LocalHostPrefix: str = "file://localhost"
const EscapedOctetWidth: int = 3

FsFileUrl(a: &Arena, path: str): OutOfMemory!str from a {
    var quoted := List[u8].New(a)
    var start := 0
    bytes := path.AsBytes()
    for i in 0..bytes.Len() {
        if bytes[i] == b'%' || bytes[i] == b'\\' {
            try quoted.Extend(bytes[start..i])
            try quoted.Extend(if bytes[i] == b'%' { b"%25" } else { b"%5C" })
            start = i + 1
        }
    }
    encoded := if start == 0 {
        try encoding.PercentEncode(a, bytes, encoding.PercentSet.Path)
    } else {
        try quoted.Extend(bytes[start..])
        try encoding.PercentEncode(a, quoted.Items(), encoding.PercentSet.Path)
    }
    prefix := if Target.os == Os.Windows && encoded.StartsWith("//") {
        FileScheme
    } else if encoded.StartsWith("/") {
        LocalFilePrefix
    } else {
        "file:///"
    }
    return try a.Fmt("{s}{p}", (s: prefix, p: encoded))
}

FsHex(c: u8): bool {
    return (c >= b'0' && c <= b'9') || (c >= b'A' && c <= b'F') || (c >= b'a' && c <= b'f')
}

// Do not reinterpret a malformed URL or an unsupported authority as a
// relative filesystem path. A literal # or ? must be percent encoded.
FsLocalUrlPath(a: &Arena, url: str): ?str from a {
    var start := LocalFilePrefix.Len()
    if url.StartsWith("file://localhost/") {
        start = LocalHostPrefix.Len()
    } else if !url.StartsWith("file:///") {
        return none
    }
    path := url[start..]
    bytes := path.AsBytes()
    if path.StartsWith("//") { return none }
    var separators := 0
    for i in 0..bytes.Len() {
        c := bytes[i]
        if c == b'?' || c == b'#' || c == b'\\' { return none }
        if c == b'/' { separators += 1 }
        if c == b'%' && (i + EscapedOctetWidth > bytes.Len() || !FsHex(bytes[i + 1]) || !FsHex(bytes[i + 2])) {
            return none
        }
    }
    raw := encoding.PercentDecode(a, path) else { return none }
    for c in raw {
        if c == 0 || (Target.os == Os.Windows && c == b'\\') { return none }
        if c == b'/' { separators -= 1 }
    }
    if separators != 0 { return none }
    decoded := str.From(raw) else { return none }
    // A local Windows URL spells the drive as /C:/.
    if Target.os == Os.Windows && raw.Len() >= 4 && raw[2] == b':' && raw[3] == b'/' {
        return some(decoded[1..])
    }
    return some(decoded)
}
