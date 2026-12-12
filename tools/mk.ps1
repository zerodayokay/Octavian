# Runs the workspace-pinned mk binary from MK_VERSION when present, otherwise
# falls back to an installed `mk` binary on PATH or standard Mk install roots.
$ErrorActionPreference = 'Stop'

$repoRoot = Split-Path -Parent $PSScriptRoot
$pinFile = Join-Path $repoRoot 'MK_VERSION'

$relPath = $null
$wantBuild = $null
if (Test-Path -LiteralPath $pinFile) {
    foreach ($line in Get-Content -LiteralPath $pinFile -Encoding UTF8) {
        if ($line -match '^path:\s*(.+)$') { $relPath = $Matches[1].Trim() }
        elseif ($line -match '^build:\s*(.+)$') { $wantBuild = $Matches[1].Trim() }
    }
}

$mkExe = $null
$usingPinned = $false
if ($relPath) {
    $candPinned = Join-Path $repoRoot ($relPath -replace '/', '\')
    if (Test-Path -LiteralPath $candPinned) {
        $mkExe = $candPinned
        $usingPinned = $true
    }
}

if (-not $mkExe) {
    $cmd = Get-Command mk -ErrorAction SilentlyContinue
    if ($cmd -and $cmd.Source -and (Test-Path -LiteralPath $cmd.Source)) {
        $mkExe = $cmd.Source
    } else {
        $installCands = @(
            (Join-Path $env:LOCALAPPDATA 'mk\current\bin\mk.exe'),
            (Join-Path $env:USERPROFILE '.mk\current\bin\mk.exe')
        )
        foreach ($cand in $installCands) {
            if ($cand -and (Test-Path -LiteralPath $cand)) {
                $mkExe = $cand
                break
            }
        }
    }
}

if (-not $mkExe) {
    [Console]::Error.WriteLine("mk.ps1: could not find 'mk'. Install Mk 0.11.1 or newer first.")
    [Console]::Error.WriteLine("  irm https://github.com/zerodayokay/Mk-Lang/releases/latest/download/install.ps1 | iex")
    exit 2
}

$mkBinDir = Split-Path -Parent $mkExe
$mkRootDir = Split-Path -Parent $mkBinDir

# Auto-locate LLVM (bundled next to mk first, then system installs) when MK_LLVM is unset.
$llvmCandidates = @(
    $env:MK_LLVM,
    (Join-Path $mkRootDir 'llvm\bin'),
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

# Auto-locate offline Mk kits when MK_KITS is unset (bundled kits next to mk first).
if (-not $env:MK_KITS) {
    foreach ($kitsCand in @((Join-Path $mkRootDir 'kits'), 'V:\Mk-wt\octavian-dogfood\kits', 'V:\Mk\kits')) {
        if ($kitsCand -and (Test-Path -LiteralPath $kitsCand)) {
            $env:MK_KITS = $kitsCand
            break
        }
    }
}

if ($usingPinned -and $wantBuild) {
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
