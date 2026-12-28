# Run from the repository root with the movie tools installed.
set -euo pipefail
ulimit -s 65536
here=$(realpath notes/verification/2026-12-29-movie-pages)
w=$(mktemp -d)
echo "Workspace $w"
export YUAMI_CACHE=off YULANG_CACHE=off
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export YUMARK_MOVIE_PYTHON=${YUMARK_MOVIE_PYTHON:-$(command -v python3)}
export YUMARK_CAPTION_FONT=${YUMARK_CAPTION_FONT:-$(kpsewhich HaranoAjiGothic-Medium.otf)}
tool=tools/yumark_movie
mkdir "$w"/{before,after,plans}
git archive 98b8c068ee | tar -x -C "$w/before"
git archive 695e9ce5b6 "$tool" | tar -x -C "$w/after"
curve=notes/verification/2026-12-26-yumark-render/curves.yu
cd "$w/before"
export CARGO_TARGET_DIR="$w/target"
cargo build --locked --offline --features syntax,pdf -p yu-core --bin yuami
cli="$CARGO_TARGET_DIR/debug/yuami"
python3 -B "$here/scenes.py" "$curve" "$w/scenes.yu"
timeout 300 "$cli" movie "$curve" --plan -o "$w/plans/curves.mp4"
timeout 300 "$cli" movie "$w/scenes.yu" --plan -o "$w/plans/scenes.mp4"
/usr/bin/time -f 'exports\t%e\t%x' -o "$w/meter.tsv" timeout 600 \
    taskset -c 8-11 "$YUMARK_MOVIE_PYTHON" -E -s -B "$here/compare.py" \
    "$w/before/$tool" "$w/after/$tool" "$w/plans" "$w/films" > "$w/exports.jsonl"
python3 -B "$here/report.py" "$w/exports.jsonl"
