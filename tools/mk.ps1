# Runs the pinned mk binary named in MK_VERSION, refusing any binary whose
# build id disagrees with MK_VERSION.
$ErrorActionPreference = 'Stop'

$repoRoot = Split-Path -Parent $PSScriptRoot
$pinFile = Join-Path $repoRoot 'MK_VERSION'
if (-not (Test-Path -LiteralPath $pinFile)) {
    [Console]::Error.WriteLine("mk.ps1: missing $pinFile")
    exit 2
}

$relPath = $null
$wantBuild = $null
$rebuildHint = $null
foreach ($line in Get-Content -LiteralPath $pinFile -Encoding UTF8) {
    if ($line -match '^path:\s*(.+)$') { $relPath = $Matches[1].Trim() }
    elseif ($line -match '^build:\s*(.+)$') { $wantBuild = $Matches[1].Trim() }
    elseif ($line -match '^rebuild:\s*(.+)$') { $rebuildHint = $Matches[1].Trim() }
}

if (-not $relPath -or -not $wantBuild) {
    [Console]::Error.WriteLine("mk.ps1: MK_VERSION lacks 'path:' or 'build:'")
    exit 2
}

$mkExe = Join-Path $repoRoot ($relPath -replace '/', '\')
if (-not (Test-Path -LiteralPath $mkExe)) {
    [Console]::Error.WriteLine("mk.ps1: pinned mk binary not found at $mkExe")
    if ($rebuildHint) {
        [Console]::Error.WriteLine("mk.ps1: rebuild with: $rebuildHint")
    }
    exit 2
}

# Auto-locate LLVM (clang / llvm-objdump / lld) when not already on PATH or MK_LLVM.
$llvmCandidates = @(
    $env:MK_LLVM,
    (Join-Path $env:LOCALAPPDATA 'Programs\LLVM\bin'),
    'C:\Program Files\LLVM\bin'
) | Where-Object { $_ -and (Test-Path -LiteralPath $_) }
if ($llvmCandidates.Count -gt 0) {
    $llvmBin = $llvmCandidates[0]
    if (-not $env:MK_LLVM) { $env:MK_LLVM = $llvmBin }
    if (-not (Get-Command clang -ErrorAction SilentlyContinue)) {
        $env:PATH = "$llvmBin;$env:PATH"
    }
}

# Auto-locate offline Mk kits when MK_KITS is unset.
if (-not $env:MK_KITS) {
    foreach ($kitsCand in @('V:\Mk-wt\octavian-dogfood\kits', 'V:\Mk\kits')) {
        if (Test-Path -LiteralPath $kitsCand) {
            $env:MK_KITS = $kitsCand
            break
        }
    }
}

$verOut = (& $mkExe version 2>&1 | Out-String).Trim()
if ($LASTEXITCODE -ne 0) {
    [Console]::Error.WriteLine("mk.ps1: '$mkExe version' failed:`n$verOut")
    exit 2
}
if ($verOut -notmatch ("\b" + [Regex]::Escape($wantBuild) + "\b")) {
    [Console]::Error.WriteLine("mk.ps1: build id mismatch for $mkExe")
    [Console]::Error.WriteLine("  expected build: $wantBuild (from MK_VERSION)")
    [Console]::Error.WriteLine("  actual version: $verOut")
    exit 2
}

# Machine-wide throttle: a heavy mk command holds one of a few lock files under .toolchain\locks,
# which worktrees share through their .toolchain junction. OCT_NO_THROTTLE=1 turns it off.
$slot = $null
$kind = $null
$slots = 0
if ($args.Count -gt 0 -and -not $env:OCT_NO_THROTTLE) {
    $sub = [string]$args[0]
    if ($sub -in 'test', 'build', 'bench') { $kind = 'heavy'; $slots = 6 }
    elseif ($sub -eq 'check') { $kind = 'check'; $slots = 8 }
}
if ($kind) {
    $lockDir = Join-Path $repoRoot '.toolchain\locks'
    try { [void][System.IO.Directory]::CreateDirectory($lockDir) } catch { $lockDir = $null }
    $deadline = [DateTime]::UtcNow.AddMinutes(30)
    while ($lockDir -and -not $slot -and [DateTime]::UtcNow -lt $deadline) {
        for ($i = 1; $i -le $slots -and -not $slot; $i++) {
            try {
                $slot = [System.IO.File]::Open((Join-Path $lockDir "$kind-$i.lock"), 'OpenOrCreate', 'ReadWrite', 'None')
            } catch { }
        }
        if (-not $slot) { Start-Sleep -Milliseconds 700 }
    }
}

$code = 2
try {
    & $mkExe @args
    $code = $LASTEXITCODE
} finally {
    if ($slot) { $slot.Dispose() }
}
exit $code
