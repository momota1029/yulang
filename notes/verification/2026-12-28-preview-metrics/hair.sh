# Additional 3D models and manuscript present on the joint reference branch.
set -euo pipefail
ulimit -s 65536
w=$(realpath "${1:?workspace}")
export YUMARK_FONTS="$w/fonts" YUAMI_CACHE=off YULANG_CACHE=off
cd "$w/before"
m=examples/yumark_layout3
for v in before after; do
    out="$w/hair-$v"
    YU_IMAGE=/dev/null timeout 180 "$w/$v-cli" test "$m/hair_tests.yu" >"$out.tests" 2>&1
    cmp "$w/hair-before.tests" "$out.tests"
    YU_IMAGE="$out.image" timeout 180 "$w/$v-debug" --flow "$m/hair_paper.yu" "$out.pdf"
    for suffix in image pdf; do cmp "$w/hair-before.$suffix" "$out.$suffix"; done
    for job in locks single portrait; do
        case $job in
            locks) args=(158 9 114) ;;
            single) args=(158 1 114) ;;
            portrait) args=(portrait) ;;
        esac
        out="$w/$job-$v"
        YU_IMAGE="$out.image" timeout 180 "$w/$v-cli" "$m/hair.yu" -- "${args[@]}" >"$out.json"
        test -s "$out.image"
        python3 -m json.tool "$out.json" >/dev/null
        for suffix in image json; do cmp "$w/$job-before.$suffix" "$out.$suffix"; done
    done
done
