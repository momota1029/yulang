#!/usr/bin/env bash
# Package one release archive for a target:
#   yuami-<version>-<target>/bin/{yuami,yuami-lsp,yuami-dap,yumark-app,math_pdf}[.exe],
#   share/yulang/examples, README.md, README.ja.md,
#   LICENSE-APACHE, LICENSE-MIT
# as dist/yuami-<target>.tar.gz (or .zip for Windows).
# --fonts creates a separate portable archive with the VSIX fonts and notices.
set -euo pipefail

usage() {
  echo "usage: scripts/package-release.sh --version <version> --target <target> --binary <path> [--lsp <path>] [--dap <path>] [--app <path>] [--typesetter <path>] [--fonts <dir>] [--out <dir>]" >&2
}

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
version="" target="" binary="" lsp="" dap="" app="" typesetter="" fonts="" out_dir="$repo_root/dist"
while [[ $# -gt 0 ]]; do
  case "$1" in
    --version) version="${2:-}"; shift 2 ;;
    --target) target="${2:-}"; shift 2 ;;
    --binary) binary="${2:-}"; shift 2 ;;
    --lsp) lsp="$2"; shift 2 ;;
    --dap) dap="$2"; shift 2 ;;
    --app) app="$2"; shift 2 ;;
    --typesetter) typesetter="$2"; shift 2 ;;
    --fonts) fonts="$2"; shift 2 ;;
    --out) out_dir="${2:-}"; shift 2 ;;
    -h | --help) usage; exit 0 ;;
    *) echo "package-release: unknown argument: $1" >&2; usage; exit 1 ;;
  esac
done
if [[ -z "$version" || -z "$target" || -z "$binary" ]]; then usage; exit 1; fi
if [[ ! -f "$binary" ]]; then echo "package-release: binary not found: $binary" >&2; exit 1; fi

edition=yuami
if [[ -n "$fonts" ]]; then
  edition=yuami-with-fonts
  faces=(
    latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf
    lmroman10-regular.otf lmroman10-bold.otf lmroman8-regular.otf
    lmromancaps10-regular.otf lmroman7-regular.otf
    LatinModernMath-LICENSE.txt HaranoAji-LICENSE.txt LatinModern-LICENSE.txt
  )
  while IFS= read -r name; do
    faces+=("${name%$'\r'}")
  done < "$repo_root/scripts/release/tex-fonts.txt"
  for f in "${faces[@]}"; do
    if [[ ! -s "$fonts/$f" ]]; then echo "package-release: missing $fonts/$f" >&2; exit 1; fi
  done
fi
package="${edition}-${version}-${target}"
stage="$out_dir/$package"
bin_name="yuami"
archive="$out_dir/${edition}-${target}.tar.gz"
if [[ "$target" == *windows* ]]; then
  bin_name="yuami.exe"
  archive="$out_dir/${edition}-${target}.zip"
fi

ext="${bin_name#yuami}"
bin_dir="$(dirname "$binary")"
names=(yuami yuami-lsp yuami-dap yumark-app math_pdf)
sources=("$binary" "${lsp:-$bin_dir/yuami-lsp$ext}" "${dap:-$bin_dir/yuami-dap$ext}" "${app:-$bin_dir/yumark-app$ext}" "${typesetter:-$bin_dir/examples/math_pdf$ext}")
for path in "${sources[@]}"; do
  if [[ ! -s "$path" ]]; then echo "package-release: missing executable: $path" >&2; exit 1; fi
done

rm -rf "$stage" "$archive"
mkdir -p "$stage/bin"
for i in "${!names[@]}"; do
  dest="$stage/bin/${names[i]}$ext"
  cp "${sources[i]}" "$dest"
  [[ "$target" == *windows* ]] || chmod 755 "$dest"
done
# Keep both spellings usable in portable archives. Tar preserves hard links.
for suffix in "" -lsp -dap; do
  src="$stage/bin/yuami$suffix$ext"
  legacy="$stage/bin/yulang$suffix$ext"
  ln "$src" "$legacy" 2>/dev/null || cp "$src" "$legacy"
done
examples="$stage/share/yulang/examples"
mkdir -p "$examples/web" "$examples/paper" "$examples/config-file-text/latency"
cp "$repo_root"/apps/yumark-app/examples/*.yu "$examples/web/"
cp "$repo_root"/apps/yumark-app/web/paper/{*.yu,limit.txt,requests.txt,p.txt,q.txt} "$examples/paper/"
cp "$repo_root"/examples/config-file-text/{slowest.yu,access.txt,errors.yu,events.txt,report.yu} "$examples/config-file-text/"
cp "$repo_root"/examples/config-file-text/latency/{README.md,a.txt,b.txt,bins.yu,curve.yu,interval.yu,build.sh,check.sh} "$examples/config-file-text/latency/"
for f in README.md README.ja.md LICENSE-APACHE LICENSE-MIT; do cp "$repo_root/$f" "$stage/$f"; done
if [[ -n "$fonts" ]]; then
  mkdir -p "$stage/share/yulang/fonts"
  for f in "${faces[@]}"; do cp "$fonts/$f" "$stage/share/yulang/fonts/$f"; done
fi

if [[ "$target" == *windows* ]]; then
  if command -v 7z >/dev/null 2>&1; then
    (cd "$out_dir" && 7z a -tzip -bso0 "$(basename "$archive")" "$package")
  elif command -v powershell.exe >/dev/null 2>&1 && command -v cygpath >/dev/null 2>&1; then
    powershell.exe -NoProfile -Command \
      "Compress-Archive -Path '$(cygpath -w "$stage")' -DestinationPath '$(cygpath -w "$archive")' -Force"
  elif command -v zip >/dev/null 2>&1; then
    (cd "$out_dir" && zip -qr "$(basename "$archive")" "$package")
  else
    echo "package-release: 7z, powershell.exe or zip is required for Windows archives" >&2
    exit 1
  fi
else
  (cd "$out_dir" && tar -czf "$(basename "$archive")" "$package")
fi
rm -rf "$stage"
echo "$archive"
