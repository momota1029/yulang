param(
    [string]$Version = $(if ($env:YUAMI_VERSION) { $env:YUAMI_VERSION } else { $env:YULANG_VERSION }),
    [string]$Prefix = $(if ($env:YUAMI_INSTALL_DIR) { $env:YUAMI_INSTALL_DIR } else { $env:YULANG_INSTALL_DIR }),
    [string]$Repo = $(if ($env:YUAMI_INSTALL_REPO) { $env:YUAMI_INSTALL_REPO } else { $env:YULANG_INSTALL_REPO }),
    [switch]$NoModifyPath
)

if ([string]::IsNullOrWhiteSpace($Version)) {
    $Version = "latest"
}
if ([string]::IsNullOrWhiteSpace($Prefix)) {
    $Prefix = Join-Path $HOME ".yuami"
    $legacy = Join-Path $HOME ".yulang"
    if (Test-Path -LiteralPath $legacy -PathType Container) { $Prefix = $legacy }
}
if ([string]::IsNullOrWhiteSpace($Repo)) {
    $Repo = "momota1029/yuami"
}
$Prefix = [System.IO.Path]::GetFullPath($Prefix)

function Resolve-YulangLatestReleaseTag {
    param([string]$Repo)

    $releasesUrl = "https://api.github.com/repos/$Repo/releases?per_page=100"
    try {
        # /releases/latest excludes prereleases. The list endpoint is newest
        # first, so select its first non-draft release outside v0.1.*, which is Yulang2.
        # Invoke-RestMethod can send the entire JSON array as one
        # pipeline object. Enumerate its elements before filtering.
        $releases = Invoke-RestMethod -Uri $releasesUrl -Headers @{ Accept = "application/vnd.github+json" } -UserAgent "yuami-installer" -ErrorAction Stop
        $release = $releases |
            Where-Object { -not $_.draft -and -not $_.tag_name.StartsWith("v0.1.") } |
            Select-Object -First 1
    } catch {
        Write-Error "install.ps1: failed to query GitHub releases for ${Repo}: $($_.Exception.Message)"
        exit 1
    }

    if ($null -eq $release -or [string]::IsNullOrWhiteSpace($release.tag_name)) {
        Write-Error "install.ps1: no published GitHub release found for $Repo"
        exit 1
    }

    return $release.tag_name
}

function ConvertTo-YulangPathEntry {
    param([string]$Path)
    return [System.IO.Path]::GetFullPath($Path).TrimEnd(
        [System.IO.Path]::DirectorySeparatorChar,
        [System.IO.Path]::AltDirectorySeparatorChar
    )
}

function Test-YulangPathContains {
    param([string]$PathValue, [string]$Entry)
    if ([string]::IsNullOrWhiteSpace($PathValue)) {
        return $false
    }

    $entryFullName = ConvertTo-YulangPathEntry $Entry
    foreach ($part in ($PathValue -split [System.IO.Path]::PathSeparator)) {
        if ([string]::IsNullOrWhiteSpace($part)) {
            continue
        }
        $partFullName = ConvertTo-YulangPathEntry $part
        if ([string]::Equals($partFullName, $entryFullName, [System.StringComparison]::OrdinalIgnoreCase)) {
            return $true
        }
    }
    return $false
}

function Add-YulangUserPath {
    param([string]$Entry)
    $skipPath = if ($env:YUAMI_NO_MODIFY_PATH) { $env:YUAMI_NO_MODIFY_PATH } else { $env:YULANG_NO_MODIFY_PATH }
    if ($NoModifyPath -or $skipPath -eq "1") {
        Write-Output "Skipped PATH update for $Entry"
        Write-Output "Add $Entry to PATH manually."
        return
    }

    $entryFullName = ConvertTo-YulangPathEntry $Entry
    $userPath = [Environment]::GetEnvironmentVariable("Path", [EnvironmentVariableTarget]::User)
    if (Test-YulangPathContains $userPath $entryFullName) {
        if (-not (Test-YulangPathContains $env:Path $entryFullName)) {
            $env:Path = "$entryFullName$([System.IO.Path]::PathSeparator)$env:Path"
        }
        Write-Output "$entryFullName is already on the user PATH"
        return
    }

    if ([string]::IsNullOrWhiteSpace($userPath)) {
        $newUserPath = $entryFullName
    } else {
        $newUserPath = "$userPath$([System.IO.Path]::PathSeparator)$entryFullName"
    }
    [Environment]::SetEnvironmentVariable("Path", $newUserPath, [EnvironmentVariableTarget]::User)
    if (-not (Test-YulangPathContains $env:Path $entryFullName)) {
        $env:Path = "$entryFullName$([System.IO.Path]::PathSeparator)$env:Path"
    }
    Write-Output "Added $entryFullName to the user PATH"
    Write-Output "Restart your terminal to use yuami from PATH."
}

$arch = [System.Runtime.InteropServices.RuntimeInformation]::OSArchitecture
switch ($arch) {
    "X64" { $target = "x86_64-pc-windows-msvc" }
    default {
        Write-Error "install.ps1: unsupported architecture: $arch"
        exit 1
    }
}

$archive = "yuami-$target.zip"
$releaseBaseUrl = if ($env:YUAMI_RELEASE_BASE_URL) { $env:YUAMI_RELEASE_BASE_URL } else { $env:YULANG_RELEASE_BASE_URL }
if (-not [string]::IsNullOrWhiteSpace($releaseBaseUrl)) {
    $baseUrl = $releaseBaseUrl.TrimEnd("/")
} elseif ($Version -eq "latest") {
    $Version = Resolve-YulangLatestReleaseTag -Repo $Repo
    $baseUrl = "https://github.com/$Repo/releases/download/$Version"
} else {
    $baseUrl = "https://github.com/$Repo/releases/download/$Version"
}

$tmp = Join-Path ([System.IO.Path]::GetTempPath()) "yulang-install-$([System.Guid]::NewGuid())"
New-Item -ItemType Directory -Path $tmp | Out-Null

try {
    $sumsPath = Join-Path $tmp "SHA256SUMS"
    $skipChecksum = if ($env:YUAMI_SKIP_CHECKSUM) { $env:YUAMI_SKIP_CHECKSUM } else { $env:YULANG_SKIP_CHECKSUM }
    if ($skipChecksum -ne "1") {
        Invoke-WebRequest -Uri "$baseUrl/SHA256SUMS" -OutFile $sumsPath -ErrorAction Stop
        if (-not (Select-String -LiteralPath $sumsPath -Pattern "\s$([regex]::Escape($archive))$" -Quiet)) {
            $archive = "yulang-$target.zip"
        }
    }
    $archivePath = Join-Path $tmp $archive

    try {
        Invoke-WebRequest -Uri "$baseUrl/$archive" -OutFile $archivePath
    } catch {
        Write-Error "install.ps1: failed to download $archive from $baseUrl"
        exit 1
    }

    if ($skipChecksum -ne "1") {
        $expectedLine = Get-Content $sumsPath | Where-Object { $_ -match "\s$([regex]::Escape($archive))$" } | Select-Object -First 1
        if ([string]::IsNullOrWhiteSpace($expectedLine)) {
            Write-Error "install.ps1: checksum entry not found for $archive"
            exit 1
        }
        $expected = ($expectedLine -split "\s+")[0]
        $actual = (Get-FileHash -Algorithm SHA256 $archivePath).Hash.ToLowerInvariant()
        if ($actual -ne $expected.ToLowerInvariant()) {
            Write-Error "install.ps1: checksum mismatch for $archive"
            Write-Error "expected: $expected"
            Write-Error "actual:   $actual"
            exit 1
        }
    }

    Expand-Archive -Path $archivePath -DestinationPath $tmp -Force
    $packageRoot = Get-ChildItem -Path $tmp -Directory | Where-Object { $_.Name -match "^(yuami|yulang)-" } | Sort-Object FullName | Select-Object -First 1
    if ($null -eq $packageRoot) {
        Write-Error "install.ps1: package root not found in archive"
        exit 1
    }

    $binDir = Join-Path $Prefix "bin"
    New-Item -ItemType Directory -Path $binDir -Force | Out-Null
    foreach ($name in @("yuami.exe", "yuami-lsp.exe", "yuami-dap.exe", "yulang.exe", "yulang-lsp.exe", "yulang-dap.exe", "yumark-app.exe", "math_pdf.exe")) {
        $source = Join-Path $packageRoot.FullName "bin/$name"
        # Older releases did not include all companion binaries.
        if ($name.StartsWith("yuami") -and -not (Test-Path -LiteralPath $source)) {
            $source = Join-Path $packageRoot.FullName ("bin/" + $name.Replace("yuami", "yulang"))
        }
        if ($name -ne "yuami.exe" -and -not (Test-Path -LiteralPath $source)) { continue }
        $installed = Join-Path $binDir $name
        Copy-Item -LiteralPath $source -Destination $installed -Force -ErrorAction Stop
        Write-Output "Installed $name to $installed"
    }
    Add-YulangUserPath $binDir
} finally {
    Remove-Item -Recurse -Force $tmp -ErrorAction SilentlyContinue
}
