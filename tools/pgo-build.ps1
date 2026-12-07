# tools/pgo-build.ps1 — End-to-end Mk 0.9.0 Profile-Guided Optimization (PGO) build pipeline for Octavian (O12B).
#
# Pipeline (per V:\Mk\doc\tools.md §10):
#   1. Build instrumented binary:   mk build --release --lto=<on|off> --pgo-gen --bin octavian -o <scratch>\octavian_pgo_gen.exe ./cmd/octavian
#   2. Train under MK_PROFILE_DIR:  tests\smoke\*.js + tests\bench\l1\*.js (default + ray tiers)
#   3. Merge profiles:              mk profile merge -o <merged.mkprof> <profDir>\*.mkprof
#   4. Build PGO-optimized binary:  mk build --release --lto=<on|off> --pgo <merged.mkprof> --bin octavian -o <OutBin> ./cmd/octavian
#   5. Verify smoke parity:         run all tests\smoke\*.js against tests\smoke\status.txt on the final PGO binary
#
# Usage:
#   .\tools\pgo-build.ps1
#   .\tools\pgo-build.ps1 -Jobs 4 -Lto off -OutBin F:\LuxJs-wt\oct-O12B\octavian-pgo.exe
#Requires -Version 7.0
[CmdletBinding()]
param(
    [int]$Jobs = 4,
    [string]$OutBin = '',
    [string]$ProfileOut = '',
    [ValidateSet('on', 'off')]
    [string]$Lto = 'on',
    [switch]$KeepProfiles,
    [switch]$SkipSmokeVerify
)
$ErrorActionPreference = 'Stop'

if ($Jobs -lt 1) { $Jobs = 1 }

$repoRoot = Split-Path -Parent $PSScriptRoot
$mk = Join-Path $repoRoot 'tools\mk.ps1'
if (-not (Test-Path -LiteralPath $mk)) {
    throw "tools/pgo-build.ps1: cannot find $mk"
}
if ([string]::IsNullOrWhiteSpace($OutBin)) {
    $OutBin = Join-Path $repoRoot 'octavian.exe'
}

$scratchRoot = "C:\mkt\oct-pgo-$PID"
$profDir = Join-Path $scratchRoot 'profiles'
$genExe = Join-Path $scratchRoot 'octavian_pgo_gen.exe'
$mergedProf = if ([string]::IsNullOrWhiteSpace($ProfileOut)) {
    Join-Path $scratchRoot 'octavian.mkprof'
} else {
    $ProfileOut
}

function Write-Pgo([string]$msg) {
    Write-Host "[pgo-build] $msg"
}

function Read-SmokeMeta([string]$path) {
    $exp = [pscustomobject]@{
        Exit           = $null
        Stdout         = [System.Collections.Generic.List[string]]::new()
        StderrContains = $null
        Args           = @()
    }
    foreach ($line in Get-Content -LiteralPath $path -Encoding UTF8) {
        if ($line -match '^//\s*expect-exit:\s*(\d+)\s*$') {
            $exp.Exit = [int]$Matches[1]
        } elseif ($line -match '^//\s*expect-stdout:\s?(.*)$') {
            $exp.Stdout.Add($Matches[1])
        } elseif ($line -match '^//\s*expect-stderr-contains:\s*(.+?)\s*$') {
            $exp.StderrContains = $Matches[1]
        } elseif ($line -match '^//\s*args:\s*(.+?)\s*$') {
            $exp.Args = @($Matches[1] -split '\s+' | Where-Object { $_ -ne '' })
        } elseif (-not ($line -match '^//') -and $line.Trim() -ne '') {
            break
        }
    }
    return $exp
}

function Invoke-ProcessCaptured([string]$exe, [string[]]$argList, [int]$timeoutMs, [hashtable]$extraEnv = $null) {
    $psi = [System.Diagnostics.ProcessStartInfo]::new()
    $psi.FileName = $exe
    $psi.WorkingDirectory = $repoRoot
    $psi.UseShellExecute = $false
    $psi.RedirectStandardOutput = $true
    $psi.RedirectStandardError = $true
    foreach ($a in $argList) {
        [void]$psi.ArgumentList.Add($a)
    }
    if ($extraEnv) {
        foreach ($k in $extraEnv.Keys) {
            $psi.Environment[$k] = [string]$extraEnv[$k]
        }
    }
    $p = [System.Diagnostics.Process]::Start($psi)
    $outTask = $p.StandardOutput.ReadToEndAsync()
    $errTask = $p.StandardError.ReadToEndAsync()
    $exited = $p.WaitForExit($timeoutMs)
    if (-not $exited) {
        try { $p.Kill($true) } catch {}
        return [pscustomobject]@{ Exit = $null; Stdout = ''; Stderr = 'timeout' }
    }
    $p.WaitForExit()
    $stdout = ($outTask.GetAwaiter().GetResult()) -replace "`r`n", "`n"
    $stderr = ($errTask.GetAwaiter().GetResult()) -replace "`r`n", "`n"
    return [pscustomobject]@{ Exit = $p.ExitCode; Stdout = $stdout; Stderr = $stderr }
}

$swTotal = [System.Diagnostics.Stopwatch]::StartNew()
New-Item -ItemType Directory -Force -Path $profDir | Out-Null
$mergedParent = Split-Path -Parent $mergedProf
if (-not [string]::IsNullOrWhiteSpace($mergedParent)) {
    New-Item -ItemType Directory -Force -Path $mergedParent | Out-Null
}

try {
    # ------------------------------------------------------------------
    # Stage 1: Build instrumented (--pgo-gen) binary
    # ------------------------------------------------------------------
    Write-Pgo "Stage 1/5: building instrumented octavian (--release --lto=$Lto --pgo-gen) -> $genExe"
    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    & $mk build -j $Jobs --release "--lto=$Lto" --pgo-gen --bin octavian -o $genExe ./cmd/octavian
    if ($LASTEXITCODE -ne 0) {
        throw "Stage 1 failed: mk build --pgo-gen exited with $LASTEXITCODE"
    }
    Write-Pgo ("Stage 1/5 done in {0:N1}s" -f $sw.Elapsed.TotalSeconds)

    # ------------------------------------------------------------------
    # Stage 2: Train across smoke + l1 benchmark workloads
    # ------------------------------------------------------------------
    Write-Pgo "Stage 2/5: collecting profiles in $profDir"
    $sw.Restart()
    $trainEnv = @{ MK_PROFILE_DIR = $profDir }
    $smokeDir = Join-Path $repoRoot 'tests\smoke'
    $smokeScripts = @(Get-ChildItem -LiteralPath $smokeDir -Filter '*.js' -File | Sort-Object Name)
    $trainRuns = 0
    foreach ($s in $smokeScripts) {
        $meta = Read-SmokeMeta $s.FullName
        $argList = @($meta.Args | Where-Object { $_ }) + ('tests\smoke\' + $s.Name)
        $r = Invoke-ProcessCaptured $genExe $argList 30000 $trainEnv
        if ($null -eq $r.Exit) {
            throw "Stage 2 training timed out on smoke $($s.Name)"
        }
        $trainRuns += 1
    }

    $benchDir = Join-Path $repoRoot 'tests\bench\l1'
    if (Test-Path -LiteralPath $benchDir) {
        $benchScripts = @(Get-ChildItem -LiteralPath $benchDir -Filter '*.js' -File | Sort-Object Name)
        foreach ($b in $benchScripts) {
            $rel = 'tests\bench\l1\' + $b.Name
            foreach ($useLockdown in @($false, $true)) {
                $modeArgs = if ($useLockdown) { @('--lockdown', $rel) } else { @($rel) }
                $r = Invoke-ProcessCaptured $genExe $modeArgs 45000 $trainEnv
                if ($null -eq $r.Exit -or $r.Exit -ne 0) {
                    throw "Stage 2 training failed on $($modeArgs -join ' '): exit=$($r.Exit) stderr=$($r.Stderr)"
                }
                $trainRuns += 1
            }
        }
    }

    # Representative JSON, RegExp, and real-world parser workloads so PGO profiles
    # builtins/json, builtins/regexp, jit/rx, halo/large, and prism/parser as hot code.
    $pgoExtraDir = Join-Path $scratchRoot 'train_scripts'
    New-Item -ItemType Directory -Force -Path $pgoExtraDir | Out-Null

    $jsonTrainPath = Join-Path $pgoExtraDir 'train_json.js'
    $jsonFixture = Join-Path $repoRoot 'tests\bench\json\keys.json'
    if (Test-Path -LiteralPath $jsonFixture) {
        $jsonText = [System.IO.File]::ReadAllText($jsonFixture, [System.Text.UTF8Encoding]::new($false))
        $escapedJson = $jsonText.Replace('\', '\\').Replace('"', '\"').Replace("`r", '').Replace("`n", '\n')
        $jsonJs = @"
var raw = "$escapedJson";
var total = 0;
for (var i = 0; i < 6; i++) {
  var parsed = JSON.parse(raw);
  total += parsed.length;
  var out = JSON.stringify(parsed);
  total += out.length;
}
if (total === 0) throw new Error("empty");
"@
        [System.IO.File]::WriteAllText($jsonTrainPath, $jsonJs, [System.Text.UTF8Encoding]::new($false))
        $r = Invoke-ProcessCaptured $genExe @($jsonTrainPath) 45000 $trainEnv
        if ($null -eq $r.Exit -or $r.Exit -ne 0) {
            throw "Stage 2 training failed on train_json.js: exit=$($r.Exit) stderr=$($r.Stderr)"
        }
        $trainRuns += 1
    }

    $rxTrainPath = Join-Path $pgoExtraDir 'train_regexp.js'
    $rxJs = @'
var r1 = /([a-zA-Z0-9._%+-]+)@([a-zA-Z0-9.-]+)\.([a-zA-Z]{2,})/;
var r2 = /(?:https?|ftp):\/\/([a-z0-9.-]+)(?::(\d+))?(\/[^\s]*)?/;
var r3 = /^(\d{4})-(\d{2})-(\d{2})T(\d{2}):(\d{2}):(\d{2})Z$/;
var inputs = [
  "user: dev.ops+42@octavian-lang.org sent",
  "see https://docs.example.org:8443/guide/jit?opt=1 ok",
  "plain text without any match 0123456789",
  "http://localhost/healthz",
  "2026-12-07T08:30:00Z"
];
var acc = 0;
for (var i = 0; i < 40000; i++) {
  var s = inputs[i % 5];
  var m1 = r1.exec(s);
  if (m1) acc += m1[1].length + m1[3].length;
  var m2 = r2.exec(s);
  if (m2) acc += m2[1].length;
  if (r3.test(s)) acc += 1;
}
if (acc === 0) throw new Error("empty");
'@
    [System.IO.File]::WriteAllText($rxTrainPath, $rxJs, [System.Text.UTF8Encoding]::new($false))
    $r = Invoke-ProcessCaptured $genExe @($rxTrainPath) 45000 $trainEnv
    if ($null -eq $r.Exit -or $r.Exit -ne 0) {
        throw "Stage 2 training failed on train_regexp.js: exit=$($r.Exit) stderr=$($r.Stderr)"
    }
    $trainRuns += 1

    $ooTrainPath = Join-Path $pgoExtraDir 'train_oo_lexer.js'
    $ooJs = @'
function Lexer(src, opts) {
  this.src = src;
  this.pos = 0;
  this.len = src.length;
  this.flags = 0;
  for (var k in opts) {
    if (opts[k]) this.flags += k.length;
  }
}
Lexer.prototype.peek = function () {
  return this.pos < this.len ? this.src.charCodeAt(this.pos) : -1;
};
Lexer.prototype.nextToken = function () {
  var c = this.peek();
  while (c === 32 || c === 9 || c === 10) {
    this.pos++;
    c = this.peek();
  }
  if (c < 0) return 0;
  var start = this.pos;
  if ((c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c === 95) {
    this.pos++;
    while (this.pos < this.len) {
      var d = this.src.charCodeAt(this.pos);
      if ((d >= 65 && d <= 90) || (d >= 97 && d <= 122) || (d >= 48 && d <= 57) || d === 95) this.pos++;
      else break;
    }
    return this.pos - start;
  }
  if (c >= 48 && c <= 57) {
    this.pos++;
    while (this.pos < this.len) {
      var n = this.src.charCodeAt(this.pos);
      if (n >= 48 && n <= 57) this.pos++;
      else break;
    }
    return (this.pos - start) + 16;
  }
  this.pos++;
  return c;
};
var sample = "function compute(alpha, beta) { var total = (alpha + beta) * 3; return total - 17; }";
var defaultOpts = { strict: true, locations: false, ranges: true, ecmaVersion: 2025 };
var sum = 0;
for (var it = 0; it < 2000; it++) {
  var lx = new Lexer(sample, defaultOpts);
  sum += lx.flags;
  var tok;
  while ((tok = lx.nextToken()) !== 0) sum = (sum + tok) | 0;
}
if (sum === 0) throw new Error("empty");
'@
    [System.IO.File]::WriteAllText($ooTrainPath, $ooJs, [System.Text.UTF8Encoding]::new($false))
    $r = Invoke-ProcessCaptured $genExe @($ooTrainPath) 45000 $trainEnv
    if ($null -eq $r.Exit -or $r.Exit -ne 0) {
        throw "Stage 2 training failed on train_oo_lexer.js: exit=$($r.Exit) stderr=$($r.Stderr)"
    }
    $trainRuns += 1

    $profFiles = @(Get-ChildItem -LiteralPath $profDir -Filter '*.mkprof' -File | Sort-Object Name)
    if ($profFiles.Count -eq 0) {
        throw "Stage 2 failed: no .mkprof files written to $profDir"
    }
    Write-Pgo ("Stage 2/5 done in {0:N1}s ($trainRuns runs, $($profFiles.Count) .mkprof files)" -f $sw.Elapsed.TotalSeconds)

    # ------------------------------------------------------------------
    # Stage 3: Merge profiles via `mk profile merge`
    # ------------------------------------------------------------------
    Write-Pgo "Stage 3/5: merging $($profFiles.Count) profiles -> $mergedProf"
    $sw.Restart()
    $mergeArgs = @('profile', 'merge', '-o', $mergedProf) + @($profFiles | ForEach-Object { $_.FullName })
    & $mk @mergeArgs
    if ($LASTEXITCODE -ne 0) {
        throw "Stage 3 failed: mk profile merge exited with $LASTEXITCODE"
    }
    $mergedSize = (Get-Item -LiteralPath $mergedProf).Length
    Write-Pgo ("Stage 3/5 done in {0:N1}s ($mergedSize bytes)" -f $sw.Elapsed.TotalSeconds)

    # ------------------------------------------------------------------
    # Stage 4: Build final PGO-optimized binary
    # ------------------------------------------------------------------
    Write-Pgo "Stage 4/5: building PGO-optimized octavian (--release --lto=$Lto --pgo $mergedProf) -> $OutBin"
    $sw.Restart()
    & $mk build -j $Jobs --release "--lto=$Lto" --pgo $mergedProf --bin octavian -o $OutBin ./cmd/octavian
    if ($LASTEXITCODE -ne 0) {
        throw "Stage 4 failed: mk build --pgo exited with $LASTEXITCODE"
    }
    $outSize = (Get-Item -LiteralPath $OutBin).Length
    Write-Pgo ("Stage 4/5 done in {0:N1}s ($outSize bytes)" -f $sw.Elapsed.TotalSeconds)

    # ------------------------------------------------------------------
    # Stage 5: Verify full smoke suite parity on the PGO binary
    # ------------------------------------------------------------------
    if (-not $SkipSmokeVerify) {
        Write-Pgo "Stage 5/5: verifying smoke suite on $OutBin"
        $sw.Restart()
        $statusPath = Join-Path $smokeDir 'status.txt'
        $status = @{}
        foreach ($line in Get-Content -LiteralPath $statusPath -Encoding UTF8) {
            $t = $line.Trim()
            if ($t -eq '' -or $t.StartsWith('#')) { continue }
            $parts = $t -split '\s+'
            if ($parts.Count -ge 2) { $status[$parts[0]] = $parts[1] }
        }
        $passCount = 0
        $failCount = 0
        foreach ($s in $smokeScripts) {
            $name = [IO.Path]::GetFileNameWithoutExtension($s.Name)
            $listed = if ($status.ContainsKey($name)) { $status[$name] } else { 'pass' }
            $meta = Read-SmokeMeta $s.FullName
            $argList = @($meta.Args | Where-Object { $_ }) + ('tests\smoke\' + $s.Name)
            $r = Invoke-ProcessCaptured $OutBin $argList 20000
            $wantOut = ($meta.Stdout | ForEach-Object { "$_`n" }) -join ''
            $ok = ($null -ne $r.Exit) -and ($r.Exit -eq $meta.Exit) -and ($r.Stdout -ceq $wantOut) -and
                  ((-not $meta.StderrContains) -or $r.Stderr.Contains($meta.StderrContains))
            if ($ok) {
                $passCount += 1
            } elseif ($listed -eq 'pass') {
                Write-Pgo "SMOKE FAIL: $name (exit=$($r.Exit) want=$($meta.Exit))"
                $failCount += 1
            }
        }
        if ($failCount -gt 0) {
            throw "Stage 5 failed: $failCount smoke test(s) failed on PGO binary ($passCount/$($smokeScripts.Count) passed)"
        }
        Write-Pgo ("Stage 5/5 done in {0:N1}s ($passCount/$($smokeScripts.Count) smoke scripts passed)" -f $sw.Elapsed.TotalSeconds)
    }

    Write-Pgo ("SUCCESS in {0:N1}s -> $OutBin" -f $swTotal.Elapsed.TotalSeconds)
} finally {
    if (-not $KeepProfiles -and (Test-Path -LiteralPath $scratchRoot)) {
        Remove-Item -LiteralPath $scratchRoot -Recurse -Force
    }
}
