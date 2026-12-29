#!/usr/bin/env sh
set -eu

repo="${YUAMI_INSTALL_REPO:-${YULANG_INSTALL_REPO:-momota1029/yuami}}"
version="${YUAMI_VERSION:-${YULANG_VERSION:-latest}}"
# Keep upgrades in place so existing PATH entries and libraries continue to work.
default_prefix="$HOME/.yuami"
if [ -d "$HOME/.yulang" ]; then default_prefix="$HOME/.yulang"; fi
prefix="${YUAMI_INSTALL_DIR:-${YULANG_INSTALL_DIR:-$default_prefix}}"
modify_path=1

usage() {
  cat >&2 <<'EOF'
usage: scripts/install.sh [--version <tag|latest>] [--prefix <dir>] [--repo <owner/repo>] [--no-modify-path]

Environment (legacy YULANG_ names are also accepted):
  YUAMI_VERSION       Release tag to install. Defaults to the newest published release that is not v0.1.* (Yulang2).
  YUAMI_INSTALL_DIR   Install prefix. Defaults to ~/.yuami or an existing ~/.yulang.
  YUAMI_INSTALL_REPO  GitHub repository. Defaults to momota1029/yuami.
  YUAMI_RELEASE_BASE_URL
                       Override release download base URL, mainly for CI smoke.
  YUAMI_NO_MODIFY_PATH
                       Set to 1 to skip shell profile PATH edits.

EOF
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --version)
      version="${2:-}"
      shift 2
      ;;
    --version=*)
      version="${1#--version=}"
      shift
      ;;
    --prefix)
      prefix="${2:-}"
      shift 2
      ;;
    --prefix=*)
      prefix="${1#--prefix=}"
      shift
      ;;
    --repo)
      repo="${2:-}"
      shift 2
      ;;
    --repo=*)
      repo="${1#--repo=}"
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
      echo "install.sh: unknown argument: $1" >&2
      usage
      exit 1
      ;;
  esac
done

if [ -z "$version" ] || [ -z "$prefix" ] || [ -z "$repo" ]; then
  usage
  exit 1
fi

canonical_install_prefix() {
  path="$1"
  if [ -d "$path" ]; then
    (cd "$path" && pwd -P)
    return
  fi

  parent="$(dirname "$path")"
  base="$(basename "$path")"
  mkdir -p "$parent"
  parent_canon="$(cd "$parent" && pwd -P)"
  if [ "$parent_canon" = "/" ]; then
    printf '/%s\n' "$base"
  else
    printf '%s/%s\n' "$parent_canon" "$base"
  fi
}

prefix="$(canonical_install_prefix "$prefix")"

need() {
  if ! command -v "$1" >/dev/null 2>&1; then
    echo "install.sh: required command not found: $1" >&2
    exit 1
  fi
}

path_contains() {
  case ":${PATH:-}:" in
    *":$1:"*) return 0 ;;
    *) return 1 ;;
  esac
}

escape_double_quoted_path() {
  printf '%s' "$1" | sed 's/\\/\\\\/g; s/"/\\"/g; s/\$/\\$/g; s/`/\\`/g'
}

remove_yulang_path_block() {
  profile="$1"
  [ -f "$profile" ] || return 0
  tmp_profile="$tmp/profile"
  awk '
    /^# >>> yulang path >>>$/ { skip = 1; next }
    /^# <<< yulang path <<<$/{ skip = 0; next }
    skip != 1 { print }
  ' "$profile" >"$tmp_profile"
  cat "$tmp_profile" >"$profile"
}

shell_profile_path() {
  shell_name="$(basename "${SHELL:-}")"
  case "$shell_name" in
    zsh) printf '%s\n' "$HOME/.zshrc" ;;
    bash) printf '%s\n' "$HOME/.bashrc" ;;
    *) printf '%s\n' "$HOME/.profile" ;;
  esac
}

install_path_entry() {
  if [ "${YUAMI_NO_MODIFY_PATH:-${YULANG_NO_MODIFY_PATH:-0}}" = "1" ] || [ "$modify_path" -eq 0 ]; then
    echo "Skipped PATH update for $bin_dir"
    echo "Add $bin_dir to PATH manually."
    return
  fi

  if path_contains "$bin_dir"; then
    echo "$bin_dir is already on PATH"
    return
  fi

  shell_name="$(basename "${SHELL:-}")"
  escaped_bin_dir="$(escape_double_quoted_path "$bin_dir")"
  if [ "$shell_name" = "fish" ]; then
    fish_dir="$HOME/.config/fish/conf.d"
    fish_profile="$fish_dir/yulang.fish"
    mkdir -p "$fish_dir"
    cat >"$fish_profile" <<EOF
# Added by Yuami installer.
if not contains -- "$escaped_bin_dir" \$PATH
    set -gx PATH "$escaped_bin_dir" \$PATH
end
EOF
    echo "Added $bin_dir to PATH in $fish_profile"
    echo "Restart your shell to use yuami from PATH."
    return
  fi

  profile="$(shell_profile_path)"
  mkdir -p "$(dirname "$profile")"
  touch "$profile"
  remove_yulang_path_block "$profile"
  cat >>"$profile" <<EOF
# >>> yulang path >>>
# Added by Yuami installer.
case ":\$PATH:" in
  *:"$escaped_bin_dir":*) ;;
  *) export PATH="$escaped_bin_dir:\$PATH" ;;
esac
# <<< yulang path <<<
EOF
  echo "Added $bin_dir to PATH in $profile"
  echo "Restart your shell to use yuami from PATH."
}



detect_target() {
  os="$(uname -s)"
  arch="$(uname -m)"
  case "$arch" in
    x86_64 | amd64) arch="x86_64" ;;
    arm64 | aarch64) arch="aarch64" ;;
    *)
      echo "install.sh: unsupported architecture: $arch" >&2
      exit 1
      ;;
  esac

  case "$os" in
    Linux) echo "${arch}-unknown-linux-gnu" ;;
    Darwin) echo "${arch}-apple-darwin" ;;
    *)
      echo "install.sh: unsupported OS: $os" >&2
      exit 1
      ;;
  esac
}

sha256_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | awk '{print $1}'
  else
    echo "install.sh: sha256sum or shasum is required" >&2
    exit 1
  fi
}

latest_release_tag() {
  releases_url="https://api.github.com/repos/${repo}/releases?per_page=100"
  if ! releases="$(curl -fsSL -H 'Accept: application/vnd.github+json' "$releases_url")"; then
    echo "install.sh: failed to query GitHub releases for $repo" >&2
    exit 1
  fi

  # /releases/latest excludes prereleases. The list endpoint is newest first,
  # so select its first non-draft release outside v0.1.* instead.
  # Read complete JSON tokens, independent of line breaks. Only fields
  # of a release itself count, never objects in its author or assets.
  latest_tag="$(
    printf '%s\n' "$releases" | LC_ALL=C awk '
      {
        rest = $0
        while (match(rest, /"([^"\\]|\\.)*"|[][{}:,]|true|false/)) {
          token = substr(rest, RSTART, RLENGTH)
          rest = substr(rest, RSTART+RLENGTH)
          if (token == "{" || token == "[") {
            depth++
            if (depth == 2) { tag = draft = key = "" }
          } else if (token == "}" || token == "]") {
            if (depth == 2 && draft == "false" && tag != "" && tag !~ /^v0\.1\./) {
              print tag
              exit
            }
            depth--
          } else if (depth == 2) {
            if (token == ",") key = ""
            else if (token == ":") continue
            else if (key == "") key = token
            else if (key == "\"draft\"") draft = token
            else if (key == "\"tag_name\"") tag = substr(token, 2, length(token)-2)
          }
        }
      }
    '
  )"
  if [ -z "$latest_tag" ]; then
    echo "install.sh: no published GitHub release found for $repo" >&2
    exit 1
  fi

  printf '%s\n' "$latest_tag"
}

need curl
need tar
need awk

target="$(detect_target)"
archive="yuami-${target}.tar.gz"
base_url="${YUAMI_RELEASE_BASE_URL:-${YULANG_RELEASE_BASE_URL:-}}"
if [ -n "$base_url" ]; then
  base_url="${base_url%/}"
elif [ "$version" = "latest" ]; then
  version="$(latest_release_tag)"
  base_url="https://github.com/${repo}/releases/download/${version}"
else
  base_url="https://github.com/${repo}/releases/download/${version}"
fi

tmp="$(mktemp -d)"
cleanup() {
  rm -rf "$tmp"
}
trap cleanup EXIT INT TERM

sums_path="$tmp/SHA256SUMS"
verify="${YUAMI_SKIP_CHECKSUM:-${YULANG_SKIP_CHECKSUM:-0}}"
if [ "$verify" != 1 ]; then
  curl -fsSL "$base_url/SHA256SUMS" -o "$sums_path"
  # Old previews published only yulang-* artifacts.
  if ! awk -v file="$archive" '$2 == file { found = 1 } END { exit !found }' "$sums_path"; then
    archive="yulang-${target}.tar.gz"
  fi
fi
archive_path="$tmp/$archive"

if ! curl -fsSL "$base_url/$archive" -o "$archive_path"; then
  echo "install.sh: failed to download $archive from $base_url" >&2
  exit 1
fi

if [ "$verify" != 1 ]; then
  expected="$(awk -v file="$archive" '$2 == file { print $1; exit }' "$sums_path")"
  if [ -z "$expected" ]; then
    echo "install.sh: checksum entry not found for $archive" >&2
    exit 1
  fi
  actual="$(sha256_file "$archive_path")"
  if [ "$actual" != "$expected" ]; then
    echo "install.sh: checksum mismatch for $archive" >&2
    echo "expected: $expected" >&2
    echo "actual:   $actual" >&2
    exit 1
  fi
fi

tar -xzf "$archive_path" -C "$tmp"
package_root="$(find "$tmp" -mindepth 1 -maxdepth 1 -type d \( -name 'yuami-*' -o -name 'yulang-*' \) | sort | head -n 1)"
if [ -z "$package_root" ]; then
  echo "install.sh: package root not found in archive" >&2
  exit 1
fi

bin_dir="$prefix/bin"
mkdir -p "$bin_dir"
# Old releases only contained the CLI. Replace via rename so a running
# language server can keep its executable open until the editor restarts.
for name in yuami yuami-lsp yuami-dap yulang yulang-lsp yulang-dap yumark-app math_pdf; do
  source="$package_root/bin/$name"
  if [ ! -f "$source" ]; then
    case "$name" in
      yuami*) source="$package_root/bin/yulang${name#yuami}" ;;
    esac
  fi
  if [ "$name" != yuami ] && [ ! -f "$source" ]; then continue; fi
  staged="$(mktemp "$bin_dir/.$name.XXXXXX")"
  cp "$source" "$staged"
  chmod 755 "$staged"
  mv "$staged" "$bin_dir/$name"
  echo "Installed $name to $bin_dir/$name"
done
install_path_entry
