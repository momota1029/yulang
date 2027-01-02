#!/usr/bin/env bash
# Check a release archive: unpack it, run a program with the packaged binary,
# then (for tar.gz) install and uninstall it with scripts/install.sh and
# scripts/uninstall.sh against a local HTTP server.
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
archive="${1:?usage: scripts/release-smoke.sh dist/yuami-<target>.<tar.gz|zip>}"
[[ -f "$archive" ]] || { echo "release smoke: archive not found: $archive" >&2; exit 1; }

python_bin="$(command -v python3 || command -v python || true)"
[[ -n "$python_bin" ]] || { echo "release smoke: python is required" >&2; exit 1; }

tmp="$(mktemp -d)"
server_pid=""
cleanup() {
  [[ -z "$server_pid" ]] || kill "$server_pid" >/dev/null 2>&1 || true
  rm -rf "$tmp"
}
trap cleanup EXIT

main="$tmp/main.yu"
cat >"$main" <<'YULANG'
{
    my a = each 1..15
    my b = each a..15
    my c = each b..15
    guard: a * a + b * b == c * c
    (a, b, c)
}.list.say
YULANG
expected='[(3, 4, 5), (5, 12, 13), (6, 8, 10), (9, 12, 15)]'

check_binary() {
  local bin="$1" out lsp dap
  out="$("$bin" run "$main" | tr -d '\r')"
  if [[ "$out" != "$expected" ]]; then
    echo "release smoke: unexpected output from $bin" >&2
    echo "$out" >&2
    exit 1
  fi
  "$bin" check "$main" >/dev/null
  # Check the distributed CLI, including the installed copy, against the doc workflow.
  cat >"$tmp/api.yu" <<'YUAMI'
-- Double an integer.
pub twice(n: int) = n + n
YUAMI
  local api
  api="$(mktemp -d "$tmp/doc.XXXXXX")/index.html"
  "$bin" doc "$tmp/api.yu" -o "$api"
  grep -Fq 'Double an integer.' "$api"
  grep -Fq 'int -&gt; int' "$api"
  lsp="$(dirname "$bin")/yuami-lsp"
  dap="$(dirname "$bin")/yuami-dap"
  if [[ "$bin" == *.exe ]]; then lsp="$lsp.exe"; dap="$dap.exe"; fi
  "$python_bin" -B "$repo_root/scripts/dap-smoke.py" "$dap"
  (cd "$repo_root" && "$python_bin" -B scripts/lsp-smoke.py "$lsp" "$bin")
}

check_documents() {
  local search="$1" sample out
  for sample in yumark_blog yumark_article/en; do
    out="$tmp/${sample##*/}.pdf"
    PATH="$search" "$bin" "$repo_root/examples/$sample/main.yu" -o "$out"
    [[ "$(head -c 5 "$out")" == "%PDF-" ]] || {
      echo "release smoke: missing or invalid PDF for $sample" >&2
      exit 1
    }
  done
}

mkdir -p "$tmp/unpack"
case "$archive" in
  *.tar.gz) tar -xzf "$archive" -C "$tmp/unpack" ;;
  *.zip) "$python_bin" -c 'import sys, zipfile; zipfile.ZipFile(sys.argv[1]).extractall(sys.argv[2])' "$archive" "$tmp/unpack" ;;
  *) echo "release smoke: unsupported archive: $archive" >&2; exit 1 ;;
esac
bin="$(find "$tmp/unpack" -type f \( -name yuami -o -name yuami.exe \) -path '*/bin/*' | head -n 1)"
[[ -n "$bin" ]] || { echo "release smoke: yuami binary not found in archive" >&2; exit 1; }
[[ "$bin" == *.exe ]] || chmod 755 "$bin"
check_binary "$bin"
# The two archives contain the same executable. Check the full bundled
# index once per platform, including different receivers of the same name.
if [[ "${archive##*/}" != yuami-with-fonts-* ]]; then
  "$bin" doc --std --json -o "$tmp/std.json"
  "$python_bin" - "$tmp/std.json" <<'PYTHON'
import json
from pathlib import Path
import sys

rows = json.loads(Path(sys.argv[1]).read_bytes())
for file, owner, name, signature in [
    ("data/list.yu", "list", "first", "list 'a -> opt 'a"),
    ("text/str.yu", "str", "len", "str -> int"),
    ("text/bytes.yu", "bytes", "len", "std::text::bytes::bytes -> int"),
]:
    matches = [r for r in rows if (r["file"], r.get("owner"), r["name"]) == (file, owner, name)]
    if len(matches) != 1 or matches[0].get("type") != signature or not matches[0]["doc"]:
        raise SystemExit(f"release smoke: missing method documentation for {owner}.{name}")
PYTHON
fi
# Check reachable standard declarations in the actual distribution.
# Both entries are checked without running initializers or invoking TeX.
for sample in yumark_statistics/sunlight yumark_article/en; do
  YUAMI_CACHE=off "$bin" check "$repo_root/examples/$sample/main.yu" >/dev/null
done
examples="$(dirname "$bin")/../share/yulang/examples"
"$repo_root/scripts/release/web-smoke.sh" "$bin" "$examples"
if [[ "${archive##*/}" == yuami-with-fonts-* ]]; then
  # The portable archive must work without the workflow's TeX installation.
  unset YUMARK_FONTS
  fonts="$(dirname "$bin")/../share/yulang/fonts"
  for notice in LatinModernMath HaranoAji LatinModern; do
    test -s "$fonts/$notice-LICENSE.txt"
  done
  mkdir "$tmp/no-tools"
  check_documents "$tmp/no-tools"
  PATH="$tmp/no-tools" "$bin" "$repo_root/scripts/release/portable-slide.yu" -o "$tmp/slide.pdf"
  [[ "$(head -c 5 "$tmp/slide.pdf")" == "%PDF-" ]] || exit 1
  echo "release smoke: portable PDF without TeX ok"
  exit 0
fi
"$python_bin" -B "$repo_root/scripts/install-smoke.py" "$archive"
"$python_bin" -B "$repo_root/scripts/uninstall-smoke.py" "$bin"
if [[ -n "${YUMARK_FONTS:-}" ]]; then
  check_documents "$PATH"
fi
echo "release smoke: archive ok"

[[ "$archive" == *.tar.gz ]] || exit 0

dist_dir="$(cd "$(dirname "$archive")" && pwd)"
archive_name="$(basename "$archive")"
sha() { if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1"; else shasum -a 256 "$1"; fi | awk '{print $1}'; }
printf '%s  %s\n' "$(sha "$archive")" "$archive_name" >"$dist_dir/SHA256SUMS"

port_file="$tmp/port"
"$python_bin" - "$dist_dir" "$port_file" <<'PY' &
import functools, http.server, pathlib, socketserver, sys
class Handler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *args): pass
handler = functools.partial(Handler, directory=sys.argv[1])
with socketserver.TCPServer(("127.0.0.1", 0), handler) as httpd:
    pathlib.Path(sys.argv[2]).write_text(str(httpd.server_address[1]))
    httpd.serve_forever()
PY
server_pid=$!
for _ in $(seq 100); do [[ -s "$port_file" ]] && break; sleep 0.05; done
[[ -s "$port_file" ]] || { echo "release smoke: local server did not start" >&2; exit 1; }

export HOME="$tmp/home" SHELL=/bin/sh
mkdir -p "$HOME"
prefix="$tmp/prefix"
YULANG_RELEASE_BASE_URL="http://127.0.0.1:$(cat "$port_file")" \
  "$repo_root/scripts/install.sh" --version smoke --prefix "$prefix" >"$tmp/install.log" 2>&1 \
  || { cat "$tmp/install.log" >&2; exit 1; }
check_binary "$prefix/bin/yuami"
"$repo_root/scripts/release/web-smoke.sh" "$prefix/bin/yuami" "$examples"
env -i HOME="$HOME" PATH=/usr/bin:/bin sh -c '. "$HOME/.profile"; command -v yuami && command -v yuami-lsp && command -v yuami-dap && command -v yulang && command -v yulang-lsp && command -v yulang-dap' >/dev/null \
  || { echo "release smoke: yuami is not on PATH after loading the profile" >&2; exit 1; }

"$repo_root/scripts/uninstall.sh" --prefix "$prefix" >/dev/null
for name in yuami yuami-lsp yuami-dap yulang yulang-lsp yulang-dap yumark-app math_pdf; do
  [[ ! -e "$prefix/bin/$name" ]] || { echo "release smoke: uninstall left $name" >&2; exit 1; }
done
if grep -qF "$prefix/bin" "$HOME/.profile" 2>/dev/null; then
  echo "release smoke: uninstall left the PATH entry" >&2; exit 1
fi
echo "release smoke: install and uninstall ok"
