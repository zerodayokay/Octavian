# Octavian's verification gate script.
#
# Usage:
#   Fast lane inner-loop gate (check + member tests + perimeter + smoke, skips slow mk-query lint):
#     .\tools\quick-gate.ps1 -Members ./engine/exec,./engine/heap -Fast
#   Full merge gate (adds full oct_lint including CS38 raw-across-collect):
#     .\tools\quick-gate.ps1 -Members ./engine/exec,./engine/heap -All
#   Scoped fast check (check only -Members instead of ./... during rapid iteration):
#     .\tools\quick-gate.ps1 -Members ./engine/exec -CheckMembers -Smoke
#
# Steps, in order, each timed:
#   (a) mk check -j <Jobs> ./... (or each -Members path when -CheckMembers is set); failure stops later steps
#   (b) mk test -j <Jobs> <member> for each -Members path
#   (c) -Perimeter: build ./tools/perimeter, run oct_perimeter.exe (enforces SX1, SX2, SX5)
#   (d) -Lint (or -NoQueryLint): build ./tools/lint, run oct_lint.exe
#   (e) -Smoke: build ./cmd/octavian, verify the complete smoke manifest with Python 3
# Exit 0 only when every enabled step passes; 1 when a step fails; 2 for a usage or setup error.
#Requires -Version 7.0
[CmdletBinding()]
param(
    [string[]]$Members = @(),
    [int]$Jobs = 4,
    [switch]$CheckMembers,
    [switch]$Fast,
    [switch]$Lint,
    [switch]$NoQueryLint,
    [switch]$Smoke,
    [switch]$Perimeter,
    [switch]$All
)
$ErrorActionPreference = 'Stop'

if ($Fast) { $Perimeter = $true; $Smoke = $true }
if ($All) { $Lint = $true; $Smoke = $true; $Perimeter = $true }
if ($Jobs -lt 1) { $Jobs = 1 }
$Members = @($Members | ForEach-Object { $_ -split ',' } | ForEach-Object { $_.Trim() } | Where-Object { $_ -ne '' })

$repoRoot = Split-Path -Parent $PSScriptRoot
$mk = Join-Path $repoRoot 'tools\mk.ps1'

$script:results = [System.Collections.Generic.List[object]]::new()
$script:failed = $false
$script:stopReason = $null

function Write-Gate([string]$msg) { [Console]::Out.WriteLine("[gate] $msg") }

# Machine-wide throttle: up to four concurrent gates across worktrees. OCT_NO_THROTTLE=1 disables it.
$script:gateSlot = $null
if (-not $env:OCT_NO_THROTTLE) {
    $lockDir = Join-Path $repoRoot '.toolchain\locks'
    try { [void][System.IO.Directory]::CreateDirectory($lockDir) } catch { $lockDir = $null }
    $deadline = [DateTime]::UtcNow.AddMinutes(45)
    $told = $false
    while ($lockDir -and -not $script:gateSlot -and [DateTime]::UtcNow -lt $deadline) {
        for ($i = 1; $i -le 4 -and -not $script:gateSlot; $i++) {
            try {
                $script:gateSlot = [System.IO.File]::Open((Join-Path $lockDir "gate-$i.lock"), 'OpenOrCreate', 'ReadWrite', 'None')
            } catch { }
        }
        if (-not $script:gateSlot) {
            if (-not $told) { Write-Gate 'waiting for a gate slot (four gates run at once on this machine)'; $told = $true }
            Start-Sleep -Milliseconds 1500
        }
    }
}

function Invoke-Mk([string[]]$mkArgs) {
    $out = & $mk @mkArgs 2>&1 | ForEach-Object { "$_" }
    $code = $LASTEXITCODE
    if ($code -ne 0) {
        $out | ForEach-Object { [Console]::Out.WriteLine("  $_") }
        Write-Gate "mk $($mkArgs -join ' ') exited $code"
        return $false
    }
    return $true
}

function Invoke-Step([string]$name, [scriptblock]$body) {
    if ($script:stopReason) {
        Write-Gate "$name SKIP ($script:stopReason)"
        $script:results.Add([pscustomobject]@{ Step = $name; Result = 'SKIP'; Seconds = 0 })
        return
    }
    Write-Gate "$name ..."
    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    $ok = $false
    try {
        $ok = [bool](& $body | Select-Object -Last 1)
    } catch {
        Write-Gate "$name threw: $($_.Exception.Message)"
        $ok = $false
    }
    $sw.Stop()
    $secs = [Math]::Round($sw.Elapsed.TotalSeconds, 1)
    $verdict = if ($ok) { 'PASS' } else { 'FAIL' }
    Write-Gate "$name $verdict (${secs}s)"
    $script:results.Add([pscustomobject]@{ Step = $name; Result = $verdict; Seconds = $secs })
    if (-not $ok) { $script:failed = $true }
}

Push-Location -LiteralPath $repoRoot
try {
    if (-not (Test-Path -LiteralPath $mk)) {
        [Console]::Error.WriteLine("quick-gate.ps1: missing $mk")
        exit 2
    }
    foreach ($m in $Members) {
        if (-not (Test-Path -LiteralPath (Join-Path $repoRoot $m) -PathType Container)) {
            [Console]::Error.WriteLine("quick-gate.ps1: member path '$m' is not a directory under $repoRoot")
            exit 2
        }
    }
    Write-Gate "root $repoRoot; jobs=$Jobs; members: $(if ($Members.Count) { $Members -join ', ' } else { '(none)' }); perimeter=$([bool]$Perimeter) lint=$([bool]$Lint) no_query_lint=$([bool]$NoQueryLint) smoke=$([bool]$Smoke)"

    # (a) check
    if ($CheckMembers -and $Members.Count -gt 0) {
        foreach ($m in $Members) {
            Invoke-Step "check $m" { Invoke-Mk @('check', '-j', "$Jobs", $m) }
        }
        if ($script:failed) { $script:stopReason = 'member check failed' }
    } else {
        Invoke-Step "check -j $Jobs ./..." { Invoke-Mk @('check', '-j', "$Jobs", './...') }
        if ($script:failed) { $script:stopReason = 'check ./... failed' }
    }

    # (b) members' tests
    foreach ($m in $Members) {
        Invoke-Step "test $m" { Invoke-Mk @('test', '-j', "$Jobs", $m) }
    }

    # (c) perimeter
    if ($Perimeter) {
        Invoke-Step 'perimeter' {
            if (-not (Invoke-Mk @('build', '-j', "$Jobs", './tools/perimeter'))) { return $false }
            $out = & (Join-Path $repoRoot 'oct_perimeter.exe') 2>&1 | ForEach-Object { "$_" }
            $code = $LASTEXITCODE
            $last = $out | Select-Object -Last 1
            if ($code -ne 0) {
                $out | ForEach-Object { [Console]::Out.WriteLine("  $_") }
                Write-Gate "oct_perimeter exited $code"
                return $false
            }
            Write-Gate "$last"
            return $true
        }
    }

    # (d) Lint. Require a successful exit and a complete report.
    if ($Lint -or $NoQueryLint) {
        $stepLabel = if ($Lint) { 'lint' } else { 'lint (--no-query)' }
        Invoke-Step $stepLabel {
            if (-not (Invoke-Mk @('build', '-j', "$Jobs", './tools/lint'))) { return $false }
            $lintArgs = if ($Lint) { @() } else { @('--no-query') }
            $out = & (Join-Path $repoRoot 'oct_lint.exe') @lintArgs 2>&1 | ForEach-Object { "$_" }
            $code = $LASTEXITCODE
            foreach ($line in $out) { Write-Gate $line }
            return ($code -eq 0 -and $out -contains 'oct_lint: ok')
        }
    }

    # (e) smoke scripts on a freshly built octavian.exe
    if ($Smoke) {
        Invoke-Step 'smoke' {
            if (-not (Invoke-Mk @('build', '-j', "$Jobs", './cmd/octavian'))) { return $false }
            & python -I -X utf8 tests/smoke/run.py ./octavian.exe 2>&1 | ForEach-Object { Write-Gate "$_" }
            return ($LASTEXITCODE -eq 0)
        }
    }
} finally {
    if ($script:gateSlot) { $script:gateSlot.Dispose() }
    Pop-Location
}

Write-Gate 'summary:'
foreach ($r in $script:results) {
    [Console]::Out.WriteLine(('  {0,-30} {1,-4} {2,7}s' -f $r.Step, $r.Result, $r.Seconds))
}
if ($script:failed) {
    Write-Gate 'FAILED'
    exit 1
}
Write-Gate 'PASSED'
exit 0
