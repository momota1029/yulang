#!/usr/bin/env bash
# From the repository root. Use a new directory outside the checkout.
set -euo pipefail
ulimit -s 65536
w=$(realpath "$1")
test -d "$w"
test -z "$(ls -A "$w")"
n=notes/verification/2026-12-27-rowan-comparison
base=03d71d43c5
export YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
mkdir "$w/fonts" "$w/flat-tree" "$w/shared-tree" "$w/tuned-tree"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
    ln -s "$(kpsewhich "$f")" "$w/fonts/$f"
done
git archive "$base:$n" tree prepare.py | tar -xf - -C "$w/flat-tree"
git archive "c26fffd8da:$n" tree prepare.py | tar -xf - -C "$w/shared-tree"
git archive "9814217544:$n" tree prepare.py | tar -xf - -C "$w/tuned-tree"

for version in before flat after tuned; do
    repo="$w/$version"
    git worktree add --detach "$repo" "$base"
    case "$version" in
        flat) python3 -B "$w/flat-tree/prepare.py" "$repo" ;;
        after) python3 -B "$w/shared-tree/prepare.py" "$repo" --shared-index ;;
        tuned) python3 -B "$w/tuned-tree/prepare.py" "$repo" --shared-index ;;
    esac
    (
        cd "$repo"
        export CARGO_TARGET_DIR="$w/target-$version"
        cargo tree -p yu-core --features syntax,pdf --edges normal,build > "$w/$version.tree"
        if [[ $version != before ]]; then
            grep 'yu-index-tree' "$w/$version.tree"
            if grep -q 'rowan v' "$w/$version.tree"; then exit 1; fi
        fi
        cargo build -j 4 --release --locked -p yu-core --features syntax,pdf --example math_pdf
    )
    bash "$n/link.sh" "$w" "$version"
    "$w/positions-$version"
    for test in cst inspect series; do
        "$w/$test-$version" > "$w/$version.$test"
        cmp "$w/before.$test" "$w/$version.$test"
    done
    for task in graphics paths; do
        src="examples/yumark_$task/main.yu"
        dest="$w/$task-$version"
        exe="$w/target-$version/release/examples/math_pdf"
        "$exe" --flow "$src" "$dest.pdf"
        "$exe" --html "$src" "$dest.html"
        echo "$version" | "$w/compile-$version" "$src" "$dest.report" > /dev/null
        for ext in pdf html report; do cmp "$w/$task-before.$ext" "$dest.$ext"; done
    done
    echo "$version" | "$w/edit-$version" "$w/edit-$version.report" > /dev/null
    cmp "$w/edit-before.report" "$w/edit-$version.report"
done
for version in after tuned; do
    python3 -B tools/census/yumark_graphics.py "$w/target-$version/release/examples/math_pdf"
done
