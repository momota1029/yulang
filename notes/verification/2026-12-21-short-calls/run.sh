#!/usr/bin/env bash
# Run both binaries in fresh processes. One warm-up pair, then AB, BA, AB.
set -euo pipefail
: "${OUT:?}" "${YUMARK_FONTS:?}"
cd "$OUT/tree"
mkdir -p "$YUMARK_FONTS"
for font in HaranoAjiGothic-Medium HaranoAjiMincho-Regular latinmodern-math \
    lmmono10-regular lmroman10-{bold,bolditalic,italic,regular} \
    lmroman{7,8}-regular lmromancaps10-regular; do
    path=$(kpsewhich "$font.otf")
    [[ -s "$path" ]]
    [[ -e "$YUMARK_FONTS/$font.otf" ]] || ln -s "$path" "$YUMARK_FONTS/$font.otf"
done
python3 - <<'PY'
from pathlib import Path
import os
out=Path(os.environ['OUT'])
common='''    my a = x*x+y
    my b = a*a+x
    my c = b*b-y
    my d = if x > y: c+y else: c-x
    d*x+d*y
'''
calls=''.join(f'curve ({i%10}.0+0.5) ({i%7}.0+1.5)\n' for i in range(256))
(out/'many.yu').write_text('my curve (x: float) (y: float) =\n'+common+calls)
calls=''.join(f'curve {{x: {i%10}.0+0.5, y: {i%7}.0+1.5}}\n' for i in range(256))
(out/'record.yu').write_text('my curve r =\n    my x = r.x\n    my y = r.y\n'+common+calls)
(out/'flat.yu').write_text((out/'record.yu').read_text().replace('if x > y: c+y else: c-x','c+y-x'))
(out/'short.yu').write_text("""my scaled(size: int, n: int) = std::int::div(size*n+500, 1000)
my larger(x: int, y: int) = if x > y: x else: y
my a = 10+1
my b = 700+50
""" + "scaled (larger a b) a\n"*256)
PY
mkdir -p "$OUT/current"
cp examples/fit_*.yu "$OUT/current/"
inputs=(examples/yumark_article/main.yu examples/showcase.yu examples/0*.yu
        examples/1[0-3]*.yu "$OUT/many.yu" "$OUT/record.yu"
        "$OUT/current/21_streaming_fit.yu" "$OUT/current/22_variable_fit.yu" "$OUT/flat.yu"
        "$OUT/short.yu" "$OUT/before/21_streaming_fit.yu" "$OUT/before/22_variable_fit.yu"
        examples/21_streaming_fit.yu examples/22_variable_fit.yu)
[[ ${#inputs[@]} == 25 ]]
[[ -x "$OUT/base" && -x "$OUT/timed" ]]
TIMEFORMAT='%3R'
time for label in b0 t0 b1 t1 t2 b2 b3 t3; do
    binary=base
    inputs_dir="$OUT/before"
    if [[ $label == t* ]]; then binary=timed; inputs_dir=examples; fi
    cp "$inputs_dir"/2[12]_*.yu "$OUT/current/"
    taskset -c 8 timeout 40 "$OUT/$binary" "${inputs[@]}" \
        >"$OUT/$label.txt" 2>"$OUT/$label.log"
    mv "$OUT/article.pdf" "$OUT/$label.pdf"
    cmp "$OUT/b0.log" "$OUT/$label.log"
    cmp "$OUT/b0.pdf" "$OUT/$label.pdf"
done
