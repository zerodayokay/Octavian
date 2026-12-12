# Train and verify a release build with the compiler pinned in MK_VERSION.
# Python 3 runs every CLI contract in tests/smoke/manifest.txt. Additional
# workloads cover the benchmark suite, JSON, RegExp and an object-based lexer.
#
#   .\tools\pgo-build.ps1
#   .\tools\pgo-build.ps1 -Jobs 4 -Lto off -OutBin .\octavian-pgo.exe -ProfileOut .\octavian.mkprof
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

$OutBin = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($OutBin)
$scratchParent = Join-Path $repoRoot '.tmp'
$scratchRoot = Join-Path $scratchParent ('oct-pgo-' + [guid]::NewGuid().ToString('N'))
$profDir = Join-Path $scratchRoot 'profiles'
$genExe = Join-Path $scratchRoot 'octavian_pgo_gen.exe'
$mergedProf = if ([string]::IsNullOrWhiteSpace($ProfileOut)) {
    Join-Path $scratchRoot 'octavian.mkprof'
} else {
    $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($ProfileOut)
}

function Write-Pgo([string]$msg) {
    Write-Host "[pgo-build] $msg"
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
New-Item -ItemType Directory -Force -Path $scratchParent | Out-Null
if ((Get-Item -LiteralPath $scratchParent -Force).Attributes -band [IO.FileAttributes]::ReparsePoint) {
    throw "Profile directory must be local to the checkout: $scratchParent"
}
New-Item -ItemType Directory -Path $scratchRoot | Out-Null
New-Item -ItemType Directory -Path $profDir | Out-Null
$mergedParent = Split-Path -Parent $mergedProf
if (-not [string]::IsNullOrWhiteSpace($mergedParent)) {
    New-Item -ItemType Directory -Force -Path $mergedParent | Out-Null
}

Push-Location -LiteralPath $repoRoot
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
    $smokeRunner = Join-Path $repoRoot 'tests\smoke\run.py'
    $previousProfileDir = $env:MK_PROFILE_DIR
    try {
        $env:MK_PROFILE_DIR = $profDir
        & python -I -X utf8 $smokeRunner $genExe --timeout 45
        if ($LASTEXITCODE -ne 0) {
            throw "Stage 2 failed: instrumented binary failed the smoke suite"
        }
    } finally {
        $env:MK_PROFILE_DIR = $previousProfileDir
    }
    $trainRuns = @(Get-Content -LiteralPath 'tests\smoke\manifest.txt' | Where-Object { $_ -and $_ -notmatch '^#' }).Count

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
        & python -I -X utf8 $smokeRunner $OutBin
        if ($LASTEXITCODE -ne 0) {
            throw "Stage 5 failed: optimized binary failed the smoke suite"
        }
        Write-Pgo ("Stage 5/5 done in {0:N1}s" -f $sw.Elapsed.TotalSeconds)
    }

    Write-Pgo ("SUCCESS in {0:N1}s -> $OutBin" -f $swTotal.Elapsed.TotalSeconds)
} finally {
    Pop-Location
    if (-not $KeepProfiles -and (Test-Path -LiteralPath $scratchRoot)) {
        $scratch = Get-Item -LiteralPath $scratchRoot -Force
        if ($scratch.FullName -ne $scratchRoot -or $scratch.Parent.FullName -ne $scratchParent -or
            $scratch.Name -notmatch '^oct-pgo-[0-9a-f]{32}$' -or ($scratch.Attributes -band [IO.FileAttributes]::ReparsePoint) -or
            ($scratch.Parent.Attributes -band [IO.FileAttributes]::ReparsePoint)) {
            throw "Unexpected profile directory: $scratchRoot"
        }
        Remove-Item -LiteralPath $scratch.FullName -Recurse -Force
    }
}
