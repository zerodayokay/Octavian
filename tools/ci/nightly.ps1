# Nightly T2 CI runner: builds oct_ci with the pinned mk and runs `oct_ci t2`,
# isolating MK_CACHE and TEMP in a per-day scratch directory.
param([string]$Root = (Resolve-Path "$PSScriptRoot\..\..").Path, [string]$Milestone = "L1")
$ErrorActionPreference = "Stop"
$day = Get-Date -Format "yyyy-MM-dd"
$scratch = Join-Path $env:TEMP "octavian-t2-$day"
New-Item -ItemType Directory -Force $scratch | Out-Null
$env:MK_CACHE = Join-Path $scratch "mk-cache"
$env:TEMP = $scratch
$env:TMP = $scratch
Set-Location $Root
& .\tools\mk.ps1 build ./tools/ci
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
& .\oct_ci.exe t2 --root . --milestone $Milestone --today $day --report (Join-Path $scratch "t2-report.md")
exit $LASTEXITCODE
