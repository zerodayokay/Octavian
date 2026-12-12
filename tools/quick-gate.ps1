# Octavian's verification gate script.
#
# Usage:
#   Fast lane inner-loop gate (check + member tests + perimeter + smoke, skips slow mk-query lint):
#     .\tools\quick-gate.ps1 -Members ./engine/exec,./engine/heap -Fast
#   Full merge gate (adds full carried-baseline oct_lint including CS38 raw-across-collect):
#     .\tools\quick-gate.ps1 -Members ./engine/exec,./engine/heap -All
#   Scoped fast check (check only -Members instead of ./... during rapid iteration):
#     .\tools\quick-gate.ps1 -Members ./engine/exec -CheckMembers -Smoke
#
# Steps, in order, each timed:
#   (a) mk check -j <Jobs> ./... (or each -Members path when -CheckMembers is set); failure stops later steps
#   (b) mk test -j <Jobs> <member> for each -Members path
#   (c) -Perimeter: build ./tools/perimeter, run oct_perimeter.exe (enforces SX1, SX2, SX5)
#   (d) -Lint (or -NoQueryLint): build ./tools/lint, run oct_lint.exe against tests\lint\carried-baseline.txt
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

    # (d) lint: every rule against carried baseline (or fast --no-query lexical lint)
    if ($Lint -or $NoQueryLint) {
        $stepLabel = if ($Lint) { 'lint (carried baseline)' } else { 'lint (--no-query)' }
        Invoke-Step $stepLabel {
            if (-not (Invoke-Mk @('build', '-j', "$Jobs", './tools/lint'))) { return $false }
            $baselinePath = Join-Path $repoRoot 'tests\lint\carried-baseline.txt'
            $baseline = @{}
            if (Test-Path -LiteralPath $baselinePath) {
                foreach ($line in Get-Content -LiteralPath $baselinePath -Encoding UTF8) {
                    $t = $line.Trim()
                    if ($t -eq '' -or $t.StartsWith('#')) { continue }
                    if ($t -notmatch '^([a-z0-9-]+)\s+(\S+)\s+(\d+)$') { Write-Gate "bad baseline line: $t"; return $false }
                    $baseline["$($Matches[1])|$($Matches[2])"] = [int]$Matches[3]
                }
            } else {
                Write-Gate "no baseline at $baselinePath; every count's baseline is 0"
            }
            $lintArgs = if ($Lint) { @() } else { @('--no-query') }
            $out = & (Join-Path $repoRoot 'oct_lint.exe') @lintArgs 2>&1 | ForEach-Object { "$_" }
            $code = $LASTEXITCODE
            $summary = $out | Where-Object { $_ -match '^oct_lint: (ok|\d+ violation\(s\))$' } | Select-Object -Last 1
            $want = $null
            if ($summary -eq 'oct_lint: ok') { $want = 0 }
            elseif ($summary -match '^oct_lint: (\d+) violation\(s\)$') { $want = [int]$Matches[1] }
            $wantCode = if ($want -eq 0) { 0 } else { 1 }
            if ($null -eq $want -or $code -ne $wantCode) {
                $out | Select-Object -Last 40 | ForEach-Object { [Console]::Out.WriteLine("  $_") }
                Write-Gate "oct_lint exited $code with summary $(if ($summary) { "'$summary'" } else { 'none' }); treated as a crash"
                return $false
            }
            $perRule = @{}
            $byKey = @{}
            $keyLines = @{}
            $rawByFile = @{}
            $findingCount = 0
            $ruleDidNotRun = $null
            foreach ($line in $out) {
                if ($line -notmatch '^(.+?):\d+: \[([a-z0-9-]+)\]') { continue }
                $file = $Matches[1]; $rule = $Matches[2]
                $findingCount++
                $perRule[$rule] = 1 + [int]$perRule[$rule]
                $key = "$rule|$file"
                $byKey[$key] = 1 + [int]$byKey[$key]
                if (-not $keyLines.ContainsKey($key)) { $keyLines[$key] = [System.Collections.Generic.List[string]]::new() }
                $keyLines[$key].Add($line)
                if ($line -match 'cannot locate pinned mk binary') { $ruleDidNotRun = $line }
                if ($rule -eq 'raw-across-collect') {
                    $rawByFile[$file] = 1 + [int]$rawByFile[$file]
                }
            }
            $info = ($perRule.Keys | Sort-Object | ForEach-Object { "$_=$($perRule[$_])" }) -join ' '
            Write-Gate "lint: $summary; by rule: $info"
            if ($findingCount -ne $want) {
                Write-Gate "oct_lint's summary says $want violation(s) but $findingCount finding lines were read; output lost"
                return $false
            }
            if ($Lint) {
                if ($ruleDidNotRun) {
                    Write-Gate "raw-across-collect did not run: $ruleDidNotRun"
                    return $false
                }
                $rawBase = ($baseline.Keys | Where-Object { $_.StartsWith('raw-across-collect|') } | ForEach-Object { $baseline[$_] } | Measure-Object -Sum).Sum
                if ([int]$rawBase -gt 0 -and $rawByFile.Count -eq 0) {
                    Write-Gate "raw-across-collect reported nothing against a baseline of $rawBase; the rule did not run, or the sweep emptied it and the baseline must be emptied too"
                    return $false
                }
            }
            $ok = $true
            foreach ($key in ($byKey.Keys | Sort-Object)) {
                $have = $byKey[$key]
                $base = if ($baseline.ContainsKey($key)) { $baseline[$key] } else { 0 }
                if ($have -gt $base) {
                    $ok = $false
                    Write-Gate "lint: [$($key.Replace('|', '] ')) has $have, baseline $base"
                    $keyLines[$key] | ForEach-Object { [Console]::Out.WriteLine("  $_") }
                }
            }
            if ($Lint) {
                $below = @($baseline.Keys | Where-Object { [int]$byKey[$_] -lt $baseline[$_] } | Sort-Object)
                if ($below.Count -gt 0) {
                    Write-Gate "lint below baseline (lower tests\lint\carried-baseline.txt): $($below | ForEach-Object { "$_ $([int]$byKey[$_])<$($baseline[$_])" })"
                }
                $total = ($rawByFile.Values | Measure-Object -Sum).Sum
                Write-Gate "raw-across-collect total $([int]$total); fatal over baseline: $(-not $ok)"
            }
            return $ok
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
