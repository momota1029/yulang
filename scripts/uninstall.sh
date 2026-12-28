#!/usr/bin/env sh
set -eu

# Keep upgrades in place so existing PATH entries and libraries continue to work.
default_prefix="$HOME/.yuami"
if [ -d "$HOME/.yulang" ]; then default_prefix="$HOME/.yulang"; fi
prefix="${YUAMI_INSTALL_DIR:-${YULANG_INSTALL_DIR:-$default_prefix}}"
remove_all=0
purge_cache=0
modify_path=1

usage() {
  cat >&2 <<'EOF'
usage: scripts/uninstall.sh [--prefix <dir>] [--all] [--purge-cache] [--no-modify-path]

Environment (legacy YULANG_ names are also accepted):
  YUAMI_INSTALL_DIR   Install prefix. Defaults to ~/.yuami or an existing ~/.yulang.

By default this removes the release-managed binary, and any versioned std roots
left by a Yulang2 install:
  <prefix>/bin/{yuami,yulang} and companion binaries
  <prefix>/lib/yulang-*

Options:
  --all          Remove the whole install prefix.
  --purge-cache  Also remove checked programs, saved source copies and legacy artifacts.
  --no-modify-path
                 Leave shell profile PATH entries untouched.
EOF
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --prefix)
      prefix="${2:-}"
      shift 2
      ;;
    --prefix=*)
      prefix="${1#--prefix=}"
      shift
      ;;
    --all)
      remove_all=1
      shift
      ;;
    --purge-cache)
      purge_cache=1
      shift
      ;;
    --no-modify-path)
      modify_path=0
      shift
      ;;
    -h | --help)
      usage
      exit 0
      ;;
    *)
      echo "uninstall.sh: unknown argument: $1" >&2
      usage
      exit 1
      ;;
  esac
done

if [ -z "$prefix" ]; then
  echo "uninstall.sh: empty prefix" >&2
  exit 1
fi

canonical_path() {
  path="$1"
  if [ -d "$path" ]; then
    (cd "$path" && pwd -P)
    return
  fi

  parent="$(dirname "$path")"
  base="$(basename "$path")"
  parent_canon="$(cd "$parent" 2>/dev/null && pwd -P)" || return 1
  if [ "$parent_canon" = "/" ]; then
    printf '/%s\n' "$base"
  else
    printf '%s/%s\n' "$parent_canon" "$base"
  fi
}

prefix_canon="$(canonical_path "$prefix" || printf '%s\n' "$prefix")"
home_canon="$(canonical_path "$HOME" || printf '%s\n' "$HOME")"
case "$prefix_canon" in
  / | "")
    echo "uninstall.sh: refusing to remove unsafe prefix: $prefix" >&2
    exit 1
    ;;
esac
if [ "$prefix_canon" = "$home_canon" ]; then
  echo "uninstall.sh: refusing to remove unsafe prefix: $prefix" >&2
  exit 1
fi

remove_path() {
  if [ -e "$1" ] || [ -L "$1" ]; then
    rm -rf "$1"
    echo "Removed $1"
  fi
}

cache_root() {
  if [ -n "${YULANG_CACHE_DIR:-}" ]; then
    printf '%s\n' "$YULANG_CACHE_DIR"
  elif [ -n "${XDG_CACHE_HOME:-}" ]; then
    printf '%s\n' "$XDG_CACHE_HOME/yulang"
  else
    printf '%s\n' "$HOME/.cache/yulang"
  fi
}

# The checked program store follows the native CLI's cache root.
# YULANG_CACHE_DIR selects the older artifact store independently.
remove_checked_cache() {
  [ -n "$HOME" ] || return 0
  case "$(uname -s)" in
    Darwin) base="$HOME/Library/Caches" ;;
    *) base="${XDG_CACHE_HOME-$HOME/.cache}" ;;
  esac
  case "$base" in
    /*) ;;
    *) return 0 ;;
  esac
  for dir in "$base" "$base/yulang" "$base/yulang/checked"; do
    [ -d "$dir" ] && [ ! -L "$dir" ] || return 0
  done
  remove_path "$base/yulang/checked"
}

remove_yulang_path_block() {
  profile="$1"
  [ -f "$profile" ] || return 0
  tmp_profile="${TMPDIR:-/tmp}/yulang-uninstall-profile.$$"
  awk '
    /^# >>> yulang path >>>$/ { skip = 1; next }
    /^# <<< yulang path <<<$/{ skip = 0; next }
    skip != 1 { print }
  ' "$profile" >"$tmp_profile"
  cat "$tmp_profile" >"$profile"
  rm -f "$tmp_profile"
}

remove_path_entries() {
  if [ "${YUAMI_NO_MODIFY_PATH:-${YULANG_NO_MODIFY_PATH:-0}}" = "1" ] || [ "$modify_path" -eq 0 ]; then
    return
  fi

  for profile in "$HOME/.profile" "$HOME/.bashrc" "$HOME/.zshrc"; do
    remove_yulang_path_block "$profile"
  done

  fish_profile="$HOME/.config/fish/conf.d/yulang.fish"
  if [ -f "$fish_profile" ]; then
    rm -f "$fish_profile"
    echo "Removed $fish_profile"
  fi
}

if [ "$remove_all" -eq 1 ]; then
  remove_path "$prefix"
else
  for name in yuami yuami-lsp yuami-dap yulang yulang-lsp yulang-dap yumark-app math_pdf; do
    remove_path "$prefix/bin/$name"
    remove_path "$prefix/bin/$name.exe"
  done

  for std_root in "$prefix/lib"/yulang-*; do
    [ -e "$std_root" ] || [ -L "$std_root" ] || continue
    remove_path "$std_root"
  done

  rmdir "$prefix/bin" "$prefix/lib" "$prefix" 2>/dev/null || true
fi

if [ "$purge_cache" -eq 1 ]; then
  remove_path "$(cache_root)"
  remove_checked_cache
fi

remove_path_entries
echo "Uninstalled Yuami from $prefix"
