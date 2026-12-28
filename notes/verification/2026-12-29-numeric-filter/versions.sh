# Recreate each of the three variants on the same reference source.
set -euo pipefail
v=$(realpath notes/verification)
d=$v/2026-12-29-numeric-filter
w=$(bash "$v/2026-12-29-selected-values/versions.sh" "${1:?new workspace}")
for name in single spare wide; do
    cp -a "$w/join" "$w/$name"
    if [[ $name == wide ]]; then
        git diff --binary c0b8a75884^ c0b8a75884 -- crates/yu-core/src \
            | git -C "$w/$name" apply --no-index
    else
        git -C "$w/$name" apply --no-index "$d/$name.patch"
    fi
done
printf '%s\n' "$w"
