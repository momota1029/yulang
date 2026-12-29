# Create one disposable source tree at the requested, previously absent path.
set -euo pipefail
m=$(realpath notes/verification/2026-12-28-vm-operands)
v=${1:?variant}
dest=${2:?new directory}
mkdir "$dest"
git archive 9028612904 | tar -x -C "$dest"
apply_range() {
    git diff --binary "$1" "$2" -- crates/yu-core/src | git -C "$dest" apply --no-index
}
apply_range ed6f692e37^ 311f6d8568
case "$v" in
    before) exit 0 ;;
    trace) (cd "$dest" && python3 -B "$m/trace.py"); exit 0 ;;
    pair) apply_range 2a05f77567^ dde2ee43c1; exit 0 ;;
    fast|binary|slim|split|tags|live|packedtag) ;;
    *) echo "Unknown variant $v" >&2; exit 2 ;;
esac
apply_range 2a05f77567^ 02f1b9ef33
patch_variant() {
    git -C "$dest" apply --no-index "$m/$1.patch"
}
case "$v" in
    fast|binary)
        patch_variant binary
        if [[ $v == fast ]]; then
            git diff --binary 02f1b9ef33^ 02f1b9ef33 -- crates/yu-core/src |
                git -C "$dest" apply --no-index --reverse
        fi ;;
    tags) patch_variant split; patch_variant live ;;
    slim) ;;
    *) patch_variant "$v" ;;
esac
