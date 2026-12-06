# Why: A Windows user needs one command that installs a released Octavian
# binary and C11 SDK without admin rights, Mk, Go, or LLVM.
#
# What: Installs Octavian on x86_64 Windows (PowerShell 5.1 or later; never
# asks for elevation).
#   irm https://github.com/zerodayokay/Octavian/releases/latest/download/install.ps1 | iex
#   pwsh -File install.ps1 [-Version 0.1.0] [-Root <dir>] [-Releases <url>] [-NoModifyPath]
#
# How: Downloads SHA256SUMS.txt over HTTPS from the newest release (or
# -Version), picks the x86_64-windows archive, verifies its SHA-256 before
# unpacking into <Root>\versions\<version>, atomically updates the junction
# <Root>\current, and adds <Root>\current to the user PATH (HKCU\Environment)
# unless -NoModifyPath is given. Root defaults to %LOCALAPPDATA%\octavian.
# Parameters may also be supplied via OCTAVIAN_VERSION, OCTAVIAN_HOME,
# OCTAVIAN_RELEASES, and OCTAVIAN_NO_MODIFY_PATH=1 for `irm ... | iex`.

try {
& {
[CmdletBinding()]
param(
    [string]$Version = $env:OCTAVIAN_VERSION,
    [string]$Root = $env:OCTAVIAN_HOME,
    [string]$Releases = $env:OCTAVIAN_RELEASES,
    [switch]$NoModifyPath
)

$ErrorActionPreference = 'Stop'
Set-StrictMode -Version 2

$OctDefaultReleases = 'https://github.com/zerodayokay/Octavian/releases'
$OctHost = 'x86_64-windows'
$OctVersionToken = '^\d+\.\d+\.\d+(-[0-9A-Za-z.]+)?$'

function Join-OctPath([string]$PathValue, [string]$Entry) {
    $norm = { param($p) $p.Trim().TrimEnd('\').ToLowerInvariant() }
    $parts = @()
    if ($PathValue) { $parts = @($PathValue.Split(';') | Where-Object { $_ -ne '' }) }
    foreach ($p in $parts) {
        if ((& $norm $p) -eq (& $norm $Entry)) { return $PathValue }
    }
    return (@($Entry) + $parts) -join ';'
}

function Test-OctAddress([string]$Address) {
    if ($Address -match '^https://') { return $true }
    return $Address -match '^http://(127\.0\.0\.1|localhost|\[::1\])(:\d+)?(/|$)'
}

function Get-OctFileUrl([string]$Base, [string]$Ver, [string]$File) {
    $b = $Base.TrimEnd('/')
    if ($Ver) { return "$b/download/v$Ver/$File" }
    return "$b/latest/download/$File"
}

function Save-OctFile([string]$Url, [string]$OutFile) {
    for ($i = 0; $i -le 10; $i++) {
        if (-not (Test-OctAddress $Url)) { throw "redirected to $Url, which is not https; nothing was installed" }
        $req = [Net.HttpWebRequest]::Create($Url)
        $req.AllowAutoRedirect = $false
        $req.UserAgent = 'octavian-install'
        try {
            $resp = $req.GetResponse()
        } catch [Net.WebException] {
            if ($null -eq $_.Exception.Response) { throw }
            $resp = $_.Exception.Response
        }
        try {
            $code = [int]$resp.StatusCode
            if ($code -ge 300 -and $code -lt 400) {
                $loc = $resp.Headers['Location']
                if (-not $loc) { throw "$Url answered $code with no Location" }
                $Url = ([Uri]::new([Uri]$Url, $loc)).AbsoluteUri
                continue
            }
            if ($code -ne 200) { throw "$Url answered $code" }
            $in = $resp.GetResponseStream()
            $out = [IO.File]::Create($OutFile)
            try { $in.CopyTo($out) } finally { $out.Dispose(); $in.Dispose() }
            return
        } finally {
            $resp.Dispose()
        }
    }
    throw "more than 10 redirects from $Url"
}

function Compare-OctVersion([string]$A, [string]$B) {
    $pa = $A.Split('-', 2); $pb = $B.Split('-', 2)
    $na = @($pa[0].Split('.') | ForEach-Object { [int]$_ })
    $nb = @($pb[0].Split('.') | ForEach-Object { [int]$_ })
    for ($i = 0; $i -lt 3; $i++) {
        if ($na[$i] -lt $nb[$i]) { return -1 }
        if ($na[$i] -gt $nb[$i]) { return 1 }
    }
    $ra = if ($pa.Count -gt 1) { $pa[1] } else { '' }
    $rb = if ($pb.Count -gt 1) { $pb[1] } else { '' }
    if ($ra -eq $rb) { return 0 }
    if ($ra -eq '') { return 1 }
    if ($rb -eq '') { return -1 }
    return [string]::CompareOrdinal($ra, $rb)
}

function Get-OctSha256([string]$File) {
    $sha = [Security.Cryptography.SHA256]::Create()
    $f = [IO.File]::OpenRead($File)
    try {
        $h = $sha.ComputeHash($f)
    } finally {
        $f.Dispose()
        $sha.Dispose()
    }
    return ([BitConverter]::ToString($h) -replace '-', '').ToLowerInvariant()
}

function Select-OctArchive([string]$Sums, [string]$Ver) {
    $best = $null
    foreach ($line in $Sums.Split("`n")) {
        $line = $line.TrimEnd("`r")
        if ($line -cnotmatch '^([0-9a-f]{64})  (octavian-(\d+\.\d+\.\d+(?:-[0-9A-Za-z.]+)?)-x86_64-windows\.zip)$') { continue }
        $c = @{ Hash = $Matches[1]; Name = $Matches[2]; Version = $Matches[3] }
        if ($Ver) {
            if ($c.Version -ceq $Ver) { return $c }
            continue
        }
        if ($null -eq $best -or (Compare-OctVersion $c.Version $best.Version) -gt 0) { $best = $c }
    }
    if ($null -eq $best) {
        $what = if ($Ver) { "octavian $Ver" } else { 'the release' }
        throw "$what has no $OctHost archive in its SHA256SUMS.txt"
    }
    return $best
}

function Set-OctJunction([string]$Link, [string]$Target) {
    $dir = Split-Path -Parent $Link
    $new = Join-Path $dir ('.current-new-' + [guid]::NewGuid().ToString('N'))
    New-Item -ItemType Junction -Path $new -Target $Target | Out-Null
    $old = $null
    if (Test-Path -LiteralPath $Link) {
        $old = Join-Path $dir ('.current-old-' + [guid]::NewGuid().ToString('N'))
        [IO.Directory]::Move($Link, $old)
    }
    try {
        [IO.Directory]::Move($new, $Link)
    } catch {
        if ($old) { [IO.Directory]::Move($old, $Link) }
        [IO.Directory]::Delete($new, $false)
        throw
    }
    if ($old) { [IO.Directory]::Delete($old, $false) }
}

function Add-OctUserPath([string]$Entry) {
    $key = [Microsoft.Win32.Registry]::CurrentUser.OpenSubKey('Environment', $true)
    try {
        $old = [string]$key.GetValue('Path', '', [Microsoft.Win32.RegistryValueOptions]::DoNotExpandEnvironmentNames)
        $new = Join-OctPath $old $Entry
        if ($new -eq $old) { return $false }
        $key.SetValue('Path', $new, [Microsoft.Win32.RegistryValueKind]::ExpandString)
    } finally {
        $key.Dispose()
    }
    [Environment]::SetEnvironmentVariable('OCTAVIAN_INSTALL_PATH_CHANGED', '1', 'User')
    [Environment]::SetEnvironmentVariable('OCTAVIAN_INSTALL_PATH_CHANGED', $null, 'User')
    return $true
}

function Get-OctLongPath([string]$Path) {
    if ($Path.StartsWith('\\?\')) { return $Path }
    if ($Path.StartsWith('\\')) { return '\\?\UNC\' + $Path.Substring(2) }
    return '\\?\' + $Path
}

function Expand-OctArchive([string]$Zip, [string]$Tree) {
    Add-Type -AssemblyName System.IO.Compression.FileSystem
    $archive = [IO.Compression.ZipFile]::OpenRead($Zip)
    try {
        foreach ($entry in $archive.Entries) {
            $norm = $entry.FullName.Replace('\', '/')
            $directory = $norm.EndsWith('/')
            $name = if ($directory) { $norm.Substring(0, $norm.Length - 1) } else { $norm }
            if (-not $name) { continue }
            foreach ($part in $name.Split('/')) {
                if (-not $part -or $part -eq '.' -or $part -eq '..' -or
                    $part -match '[<>:"\\|?*\x00-\x1f\x7f]|[. ]$' -or
                    $part -match '^(CON|PRN|AUX|NUL|COM[1-9]|LPT[1-9]) *(\.|$)') {
                    throw "unsafe archive entry '$($entry.FullName)'"
                }
            }
            $path = "$Tree\" + $name.Replace('/', '\')
            if ($directory) {
                if ($entry.Length -ne 0) { throw "archive directory '$name' contains data" }
                [IO.Directory]::CreateDirectory($path) | Out-Null
            } else {
                [IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($path)) | Out-Null
                [IO.Compression.ZipFileExtensions]::ExtractToFile($entry, $path)
            }
        }
    } finally {
        $archive.Dispose()
    }
}

function Install-Octavian {
    if (-not $Releases) { $Releases = $OctDefaultReleases }
    if (-not $Root) { $Root = Join-Path $env:LOCALAPPDATA 'octavian' }
    $Root = [IO.Path]::GetFullPath([IO.Path]::Combine((Get-Location -PSProvider FileSystem).ProviderPath, $Root))
    if ($env:OCTAVIAN_NO_MODIFY_PATH -eq '1') { $NoModifyPath = $true }
    if (-not (Test-OctAddress $Releases)) { throw "the release address $Releases is not https" }
    if ($Version) {
        $Version = $Version -replace '^v', ''
        if ($Version -cnotmatch $OctVersionToken) { throw "-Version $Version is not a version (major.minor.patch[-pre])" }
    }
    $ProgressPreference = 'SilentlyContinue'
    try { [Net.ServicePointManager]::SecurityProtocol = [Net.ServicePointManager]::SecurityProtocol -bor [Net.SecurityProtocolType]::Tls12 } catch { }

    $versions = Join-Path $Root 'versions'
    New-Item -ItemType Directory -Force -Path $versions | Out-Null
    $work = Join-Path $versions ('.install-' + [guid]::NewGuid().ToString('N'))
    New-Item -ItemType Directory -Path $work | Out-Null
    try {
        $sumsFile = Join-Path $work 'SHA256SUMS.txt'
        Save-OctFile (Get-OctFileUrl $Releases $Version 'SHA256SUMS.txt') $sumsFile
        $a = Select-OctArchive ([IO.File]::ReadAllText($sumsFile)) $Version
        $dest = Join-Path $versions $a.Version
        if (Test-Path -LiteralPath $dest) {
            Write-Output "octavian $($a.Version) is already in $dest"
        } else {
            $zip = Join-Path $work $a.Name
            Save-OctFile (Get-OctFileUrl $Releases $a.Version $a.Name) $zip
            $got = Get-OctSha256 $zip
            if ($got -ne $a.Hash) { throw "$($a.Name): SHA-256 $got, but SHA256SUMS.txt says $($a.Hash); nothing was installed" }
            $tree = Get-OctLongPath (Join-Path $work 'tree')
            Expand-OctArchive $zip $tree
            $top = "$tree\octavian-$($a.Version)-$OctHost"
            if (-not [IO.File]::Exists("$top\octavian.exe")) { throw "$($a.Name) holds no octavian.exe; nothing was installed" }
            [IO.Directory]::Move($top, (Get-OctLongPath $dest))
            Write-Output "unpacked octavian $($a.Version) to $dest"
        }
        Set-OctJunction (Join-Path $Root 'current') $dest
        Write-Output "current is octavian $($a.Version)"
    } finally {
        try { [IO.Directory]::Delete((Get-OctLongPath $work), $true) } catch { }
    }

    $entry = Join-Path $Root 'current'
    if ($NoModifyPath) {
        Write-Output "PATH was not changed; add this directory to your PATH: $entry"
    } elseif (Add-OctUserPath $entry) {
        Write-Output "added $entry to your user PATH; open a new terminal and run: octavian --version"
    } else {
        Write-Output "$entry is already on your user PATH"
    }
}

Install-Octavian
} @args
} catch {
    throw
}
