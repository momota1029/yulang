# 2026-12-24　順序付き加算と初回の検査を再現する

[結果と解釈](README.md)・[集計と起動の標本](samples.csv)・[丸めを含む順序付き加算](../../design/2026-12-24-ordered-addition.md)・[推論の設計](../../design/2026-12-22-inference-cost.md)

## 比較した版

- 基準版は `f63b78db367e859b73a442f0a35e23dca64f4872`。
- 変更後は `4140a925fd8bec1e08136dc1f14aaacf8a33322a`、ツリーは
  `c215e589c26c25b88c9c0f20ee27cf04218f641a`。この後の差分は記録と検証用のスクリプトに限る。
- 両版とも HDF5、左右別ファイルの読み取り、リスト内の欠損値の格納、構成子を初期値にする畳み込み、
  引数なし演算子を隠す局所名、明示された `Display` の修正を含む。
  統計関数、外部ライブラリ、標準の行読み取り関数、Yumark の組版変更は両版で共通。
- Linux x86-64、WSL2 6.18.58.1、Intel Core i7-12700、rustc 1.100.1、Cranelift 0.135.11、Python 3.14.4、
  NumPy 2.3.5、R 4.5.2。R は作業用に展開し、R 本体を
  `--no-echo --no-restore --vanilla` で起動するシェルで `Rscript` の呼出しを受けた。
  R の起動時間にはこのシェルを含む。R と NumPy はともに OpenBLAS 0.3.32、中央値の照合には
  matrixStats 1.5.0 と jsonlite 2.0.0 を使った。
- 計測用プロセスは論理 CPU 8 に固定。BLAS と OpenMP は各 1 スレッド。
  共有環境で、他の作業の影響や CPU の周波数変動は除けない。

## ビルド

変更後のルートで実行する。`base_tree` は基準版の worktree、
`work` は比較専用の空のディレクトリで、どちらも絶対パスを使う。
`cargo clean` の対象はこの作業用ディレクトリ内の yu-core と yulang-lsp の release ビルドに限る。

```bash
export CARGO_TARGET_DIR="$work/target" CARGO_BUILD_JOBS=4
export TMPDIR="$work/tmp" XDG_CACHE_HOME="$work/cache" RUST_MIN_STACK=33554432
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
mkdir -p "$TMPDIR" "$XDG_CACHE_HOME"
ulimit -s 65536
bin="$CARGO_TARGET_DIR/release"
old="$work/before"
oldjit="$work/before-jit"
new="$work/current"
v=notes/verification/2026-12-24-ordered-folds
probes=notes/verification/2026-12-22-inference-costs
tools=tools/script-time

build_yu() {
    cargo build --locked --release -p yu-core --features "$1" --lib --bin yulang
}
(cd "$base_tree" && build_yu syntax,pdf)
cp -a --reflink=auto "$bin" "$old"
(cd "$base_tree" && build_yu syntax,pdf,jit)
cp -a --reflink=auto "$bin" "$oldjit"
cargo clean --locked --release -p yu-core
build_yu syntax,pdf
cp -a --reflink=auto "$bin" "$new"
build_yu syntax,pdf,jit
```

比較用プログラムは [compare.py](../../../tools/script-time/compare.py) から
`rustc --edition 2024 -O` で各版のライブラリにリンクする。
各 release ディレクトリには対応する `mimalloc` の rlib が一つ必要になる。

## 実行時間

この環境の NumPy は既定でシステムの BLAS 3.12.1 に動的リンクする。
以下の `blas_dir` は作業用の OpenBLAS pthread 版の `libblas.so.3` と
`liblapack.so.3` があるディレクトリ。測定前に 12 種類の計算を通し、
NumPy のプロセスの `/proc/self/maps` でライブラリの実体を検査した。
既に別の BLAS を組み込んだ NumPy では、この環境変数だけで切り替わるとは限らない。

```bash
export LD_LIBRARY_PATH="$blas_dir${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
args=("$old" "$new" --baseline-jit "$oldjit" --jit "$bin" --cpu 8 --counts --r --pairs 15)
python3 -B "$tools/summaries.py" "${args[@]}" --prepared > "$work/prepared.jsonl"
python3 -B "$tools/summaries.py" "${args[@]}" > "$work/full.jsonl"
python3 -B "$tools/launch.py" "$old" "$new" --jit "$bin" --cpu 8 --pairs 5 \
    --case average > "$work/launch.jsonl"
```

[式と入力の生成](../../../tools/script-time/summaries.py)と
[R の計算](../../../tools/script-time/summaries.R)を参照。
`summaries.py` は各式を一度検査し、1 回ごとに新しい VM で実行する。
予熱 1 回の後、版の順序を交替して 15 組を測る。NumPy と R も各回で入力を作り直す。
Yulang は全バイトを照合する。NumPy と R の結果は `average`、`pairs`、
`permuted_*` が同値、ほかは相対誤差 2 × 10⁻¹⁴ 以内を条件とする。
選択した列については長さと指定した両端の値を照合する。別の境界テストでは全列を照合する。
`--counts` は最後に計測外の VM で実行経路を調べる。両 JIT 版で少なくとも
一つは実際に機械語を使ったことを検査する。

`launch.py` はプロセス起動と終了を含み、保存ありの測定では最初の 1 回で
作成したファイルが 5 回の測定を通じて変化しないことを検査する。

`samples.csv` は各 JSON 行の `sample` が 0 なら `warmup_ns`、1 以降なら
同じ番号の `pairNN_ns` に入れる。下記 `start.py` のミリ秒はナノ秒に換算して丸めた。
予熱を除き、中央値と両端、Python の `statistics.quantiles(n=4, method="inclusive")`
に従う第 1・第 3 四分位をミリ秒で示す。倍率も四捨五入前の標本から計算した。
LS の計測は `lsp.py` が表示する中央値と両端を別に記載する。

## 区間の機械語

Linux x86-64 で通常版と JIT 版の実行ファイルを調べた。
どちらも Rust コンパイラが生成した `wide` は、単純和と補償和のそれぞれに
1 列の入力と 2 列の四則演算があり、計 10 通りだった。
すべてに 256 ビットの `vaddpd` と `vsubpd` があり、融合積和命令はなかった。
静的な命令を調べる手順であり、実行回数は数えていない。
CPU が AVX2 を持つ場合にこれらを選ぶ。Cranelift の生成コードはこの検査に含まれない。

```bash
python3 -B - "$new/yulang" "$bin/yulang" <<'PY'
import re, subprocess, sys
for binary in sys.argv[1:]:
    count = 0
    for line in subprocess.check_output(["nm", "-CS", binary], text=True).splitlines():
        if "packed::residual::interval::wide::<" not in line:
            continue
        begin, size = (int(s, 16) for s in line.split()[:2])
        code = subprocess.check_output(["objdump", "-d", f"--start-address={begin}",
                                        f"--stop-address={begin+size}", binary], text=True)
        for op in ("vaddpd", "vsubpd"):
            assert re.search(rf"\b{op}\b[^\n]*%ymm", code)
        assert not re.search(r"\bvfn?m(?:add|sub)", code)
        count += 1
    print(binary, count)
PY
```

## 初回の推論と保存結果の読み出し

```bash
mkdir -p "$work/input"
input="$work/input/pipe"
python3 -B notes/verification/2026-12-23-bioc-callbacks/inputs.py "$input"
printf 'use std::stats::*\nsay: mean [2,3,4]\n' > "$work/input/small.yu"
printf '3.0\n' > "$work/input/small.out"
sources=("$input/mean.yu" "$input/disk_160.yu" "$work/input/small.yu")
for dir in "$old" "$new"; do
    search=()
    allocators=()
    for d in "$dir"/deps "$dir"/build/*/*/out; do
        [[ -d "$d" ]] || continue
        search+=(-L "dependency=$d")
        for lib in "$d"/libmimalloc-*.rlib; do
            if [[ -f "$lib" ]]; then allocators+=("$lib"); fi
        done
    done
    [[ ${#allocators[@]} == 1 ]] || exit 1
    link=(rustc --edition 2024 -O "$probes/prepare.rs" "${search[@]}"
        --extern "yu_core=$dir/libyu_core.rlib" --extern "mimalloc=${allocators[0]}")
    "${link[@]}" -o "$dir/resident"
    "${link[@]}" --cfg counts -o "$dir/alloc"
    YULANG_CACHE=off taskset -c 8 "$dir/alloc" "${sources[@]}" \
        examples/bioc/views.yu "$input/disk_late.yu"
done
python3 -B "$v/start.py" "$old" "$new" "${sources[@]}" --cpu 8 --pairs 15 > "$work/start.jsonl"
python3 -B "$v/samples.py" "$work" > "$work/samples.csv"
```

[prepare.rs](../2026-12-22-inference-costs/prepare.rs) は同じプロセスで
標準の環境を一度構築する。ファイル本文を読み込んだ後から実行器の選択までの
スレッド CPU 時間が `prepare`、解放までが `total`、後者の経過時間が `wall`。
各回で全宣言を検査し、レジスタ実行器が選ばれたことを確かめる。
確保の観測は時間の測定と別に行い、`alloc` と `realloc` の要求回数と要求バイト数を
加算する。再確保時は新しいサイズ全体を加算しており、常駐メモリとは異なる。
同じプロセスの各入力を 2 回ずつ検査するため、標準ライブラリの構文情報などは
前の呼出しから引き継ぐことがある。

[start.py](start.py) は各組・各版で空の保存先を使う。保存を無効にした実行、
最初の保存、同じ入力の再実行をそれぞれ別プロセスで測る。終了状態、出力、診断と
保存ファイルの数を調べ、再実行ではファイル名・inode・更新時刻・サイズを照合する。
予熱後の 15 組で先に測る版を交替する。ファイルシステムのページキャッシュは消さない。
[集計用スクリプト](samples.py) はこの起動時間と先の三つの JSONL を読み、
入力・版・区間ごとの標本を 214 行にまとめる。

## 仮の型検査で複製する表

二つの作業コピーだけに記録処理を足した。`syntax` のライブラリのテストで
`Prelude::standard()` を一度作り、上から順に各ファイルを 1 回ずつ
[prepare.rs](../2026-12-22-inference-costs/prepare.rs) と同じ引数で
`run_selected` に渡す。`YULANG_CACHE=off` で `cargo test --locked -p yu-core
--features syntax --lib -- --nocapture --test-threads=1` にこの検査の名前だけを加えた。
記録を含むビルドの時間やメモリ使用量は比較しない。

- [Graph::snapshot](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/sites.rs) の
  入口で回数と `operator_sites`、`parameters`、`handled` の長さをそれぞれ記録した。
  「表」は順にこの三つが空でなかった回数。旧版では毎回その内容が複製される。
- 新版では `SiteTable::share` が `Local` から `Shared` に移った回数と、
  `edit` が `Rc::strong_count > 1` で `Rc::make_mut` を呼んだ回数を型ごとに数えた。
  前者は共有を開始する費用、後者が書き込みに必要な表全体の複製である。
  従来から共有していた `origins` と `dispatch` はここに含めない。
- [Graph::probe](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph.rs) では
  退避前の `operators.len()` を合計した。旧版は複製してから消す。
  「未処理」は新版で複製せずに済んだこの要素数である。

| ファイル | snapshot | 表（演算子 / 引数 / 効果） | 共有の開始 | 書き込み時の複製 | probe | 未処理 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `mean.yu` | 1,353 | 942 / 1,067 / 372 | 479 / 559 / 153 | 20 / 142 / 0 | 951 | 2,828 |
| `disk_160.yu` | 481 | 0 / 481 / 1 | 0 / 161 / 1 | 0 / 0 / 0 | 161 | 160 |
| `small.yu` | 131 | 121 / 124 / 73 | 55 / 59 / 25 | 1 / 17 / 0 | 69 | 277 |
| `views.yu` | 516 | 366 / 462 / 219 | 192 / 262 / 98 | 3 / 87 / 0 | 345 | 889 |
| `disk_late.yu` | 2 | 0 / 2 / 1 | 0 / 2 / 1 | 0 / 0 / 0 | 2 | 0 |
| `10_effect_handler.yu` | 1 | 1 / 0 / 0 | 1 / 0 / 0 | 0 / 0 / 0 | 1 | 3 |

`snapshot` と `probe` の回数、空でない表の数、各表の延べ要素数と未処理の数は
新旧で一致した。例えば `mean.yu` では空でない表が延べ 2,381 個あり、
1,191 回の共有開始と 162 回の書き込み時の複製で扱えた。グラフのポートなどは
別に複製している。表の大きさは一定ではないため、回数の比を時間やバイト数の比には使えない。

## 言語サーバーと CLI

```bash
(
    export CARGO_TARGET_DIR="$work/target-ls"
    meter="$PWD/$v/live.py"
    (cd "$base_tree" && cargo build --locked --release -p yulang-lsp --message-format=json) \
        > "$work/ls.before.jsonl"
    cp "$CARGO_TARGET_DIR/release/yulang-lsp" "$work/ls.before"
    (cd "$base_tree" && python3 -B "$meter" build "$work/ls.before.jsonl" \
        before "$work/live.before")
    cargo clean --locked --release -p yu-core -p yulang-lsp
    cargo build --locked --release -p yulang-lsp --message-format=json > "$work/ls.current.jsonl"
    cp "$CARGO_TARGET_DIR/release/yulang-lsp" "$work/ls.current"
    python3 -B "$v/live.py" build "$work/ls.current.jsonl" current "$work/live.current"
    cargo build --release --locked -p yu-core -p yulang-lsp \
        --features yu-core/syntax,yu-core/pdf --bin yulang --bin yulang-lsp
    python3 -B scripts/lsp-smoke.py "$CARGO_TARGET_DIR/release/yulang-lsp" \
        "$CARGO_TARGET_DIR/release/yulang"
    python3 -B scripts/lsp-smoke.py "$CARGO_TARGET_DIR/release/yulang-lsp" "$new/yulang"
)
servers=("$work/ls.before" "$work/ls.current")
python3 -B "$probes/lsp.py" "${servers[@]}"
YULANG_CACHE=off taskset -c 8 python3 -B "$probes/lsp.py" \
    "${servers[@]}" "${sources[@]}" -n 15
```

[編集の検査](../2026-12-22-inference-costs/lsp.py)は両サーバーの通知と応答を比較する。
時間の測定では同じソースを開閉してから、開いたままリストの要素を交互に変更する。
各操作の予熱は 1 回で、15 組を測る。どちらも `yulang-lsp` 単独のビルドを使う。
一方、別プロセスとの保存結果の共有は同じ機能構成で検査する。
初期の検査で `syntax` のサーバーと `syntax,pdf` の CLI を組み合わせると
CLI が検査し直してファイルを置き換えた。
[保存形式の版](../../../crates/yu-core/build/image.rs)にビルド機能が入るため、
この組み合わせでの再利用は期待できない。

## 結果と失敗の一致

```bash
bins=("$old/yulang" "$new/yulang" "$bin/yulang")
export YULANG_CACHE=off
python3 -B "$v/ordered.py" "${bins[@]}"
python3 -B "$v/powers.py" "${bins[@]}" "$oldjit/yulang"
python3 -B "$v/candidates.py" "$old/yulang" "$new/yulang" "$oldjit/yulang" "$bin/yulang"
lanes=crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes
sed -n '/^#\[derive(Clone, Copy, Debug)\]$/,$p' "$lanes/portable/packed/residual.rs" > "$work/sum.rs"
SUM_RS="$work/sum.rs" rustc --edition 2024 -O "$v/stress.rs" -o "$work/stress"
"$work/stress"
python3 -B notes/verification/2026-12-23-statistics-throughput/columns.py "${bins[@]}"
python3 -B notes/verification/2026-12-23-numeric-traversals/equivalence.py "${bins[@]}" --examples
for cli in "$old/yulang" "$new/yulang" "$bin/yulang"; do
    python3 -B tools/bioc/compare_fastq.py "$cli" --plain
done
python3 -B tools/stats/check_methods.py "$new/yulang"
python3 -B tools/bioc/check_methods.py "$new/yulang"
python3 -B tools/bioc/check_guide.py "$new/yulang"
python3 -B tools/bioc/compare_summaries.py "$new/yulang"
python3 -B tools/bioc/compare_intervals.py "$new/yulang"
python3 -B tools/bioc/compare_medians.py "$old/yulang" --write-yu "$work/reference"
python3 -B tools/bioc/compare_medians.py "$new/yulang" --write-yu "$work/median"
python3 -B tools/bioc/compare_medians.py "$bin/yulang"
diff -qr "$work/reference" "$work/median"
python3 -B - "$work/reference" "${bins[@]}" <<'PY'
from pathlib import Path
import subprocess, sys

sources = sorted(Path(sys.argv[1]).glob("*.yu"))
assert sources and len(sys.argv) == 5
total = 0
for path in sources:
    outputs = []
    for exe in sys.argv[2:]:
        run = subprocess.run([exe, "run", path], capture_output=True, timeout=300)
        assert run.returncode == 0 and not run.stderr and run.stdout, (exe, path, run.stderr)
        outputs.append(run.stdout)
    assert outputs[0] == outputs[1] == outputs[2], path
    total += len(outputs[0])
print(len(sources), "programs,", total, "bytes matched")
PY
unset YULANG_CACHE
```

[外部の畳み込み](ordered.py)は積・和・差・商・積の順に同じライブラリを書き換える。
各版で保存なしと、同じ保存先での 2 回の実行を比べる。長さ 0、1、127、128、129、
255、256、257、1,025、35,011 の列に対して、主成分の和・補償項・単純和を
Python で逐次評価し、Yulang の出力を binary64 に読み戻して各成分のビット列を照合する。
未使用の関数に未知名や型不一致があれば、前の保存結果があっても実行前に失敗し、
エラー位置を含めて診断が同じことを検査する。

[大きさと初期値を変える検査](powers.py) は、初期の和の符号と二進指数、
補償項、列の符号、区間の長さを変える。四つのビルドの出力を比較し、三つの
成分を同じ方法で逐次評価と照合する。指数は −949 から 1022 の間の 12 種類。
入力の一部では区間の条件を満たせず、逐次計算に戻ることを想定している。

[名前の候補を変える検査](candidates.py) は呼び出し側を固定して外部ファイルを
書き換える。入れ子のモジュールで `any` と `all` を同じ長さで入れ替え、
両方ともない条件や、`loop::next` とリスト内の `do` の有無も試す。
局所名 `next` はどの場合も同じにした。四つのビルドでそれぞれ保存先を分け、
書き換え直後は保存ファイルが変わり、深さだけを変えた場合はファイル名・inode・
更新時刻・サイズが変わらないことを確かめる。

## Rust、Lean と Playground

```bash
export CARGO_PROFILE_TEST_DEBUG=0 CARGO_PROFILE_DEV_DEBUG=0
export CARGO_PROFILE_TEST_CODEGEN_UNITS=128 CARGO_PROFILE_DEV_CODEGEN_UNITS=128
export CARGO_BUILD_JOBS=3
features=syntax,pdf,jit,cps-experiment
cargo test --locked -p yu-core --features "$features" --lib -- \
    branch::condition machine::lanes graph::sites bindings::parameter_shape rows::library:: \
    --test-threads=3
cargo fmt --check
rustfmt --edition 2024 --check tools/script-time/invocations.rs
rustfmt --edition 2024 --check "$v/live.rs"
rustfmt --edition 2024 --check --config skip_children=true "$v/stress.rs"
cargo xtask check-graph
cargo check --workspace --locked
cargo check --locked -p yu-playground --target wasm32-unknown-unknown
cargo test --locked -p yulang-lsp -p yu-playground -- --test-threads=3
cargo test --locked -p yu-syntax --test case_like_labels -- --test-threads=3
cargo test --locked -p yu-core --features "$features" --no-fail-fast --lib --tests -- \
    --test-threads=4

tests=(cps_runtime cli_cps script_stats script_modules script_reexports
    script_reference_annotations script_rows script_surface script_patterns
    script_resumed_hygiene script_incremental script_escape script_handlers
    script_float_rows script_nested_columns fold script_file_chunks
    script_shape_diagnostics script_order script_aliases script_text script_hdf5
    script_read_stream script_fastq script_pairs)
targets=()
for t in "${tests[@]}"; do targets+=(--test "$t"); done
cargo test --locked -p yu-core --features syntax,pdf --no-fail-fast --lib \
    "${targets[@]}" -- --test-threads=4
CMAKE=/usr/bin/cmake cargo test --locked -p yu-core --features hdf5,pdf,read-streams \
    --test script_hdf5 --test script_float_rows --test script_read_stream \
    --test script_fastq --test script_pairs -- --test-threads=2
```

最初の HDF5 ビルドは PATH 上の Python 版 CMake が起動できなかった。
この検査にはシステムの CMake 4.2.3 を明示した。
フォントを使う検査では `YUMARK_FONTS` に Harano Aji の明朝 Regular とゴシック
Medium、Latin Modern Math、[本文用の各書体](../../../crates/yu-core/examples/math_pdf/texts.rs)
の `ROMAN`、`JAPANESE`、`LIBERATION` が入ったディレクトリを指定する。
時間の計測を目的とする無視指定のテストは実行対象に含めない。

```bash
export LM_MATH="$(kpsewhich latinmodern-math.otf)"
export STIX_MATH="$(kpsewhich STIXTwoMath-Regular.otf)"
export YUMARK_LIST_FONT="$YUMARK_FONTS/HaranoAjiMincho-Regular.otf"
cargo test --locked -p yu-core --features "$features" --no-fail-fast --lib \
    --bin yulang --test cli_pdf --test yumark_session -- --ignored \
    companion_designs_use_their_own_slots list_wrapping_pagination \
    only_flowing_slides word_shapes_follow spanning_geometry_notes \
    each_step_replays expose_one_embedding inline_code_in_a_table \
    notes_typeset_the_manuscript proposals_and_author_paths ams_diagrams_and_run_in_titles \
    measured_ams_article measured_slides read_typed_pages session_print_matches_fresh_compile \
    slide_export_uses_only --test-threads=1

(
    export LEAN_NUM_THREADS=3
    cd lean
    lake build --wfail
    lake env lean --trust=0 Audit.lean
    for run in $(awk '/lake env lean --trust=0 --run/ {print $NF}' ../.github/workflows/lean.yml); do
        lake env lean --trust=0 --run "$run"
    done
)

sh web/playground/scripts/build-wasm.sh
node web/playground/scripts/check.mjs
```

[Playground の既存の照合](../2026-12-23-statistics-throughput/verification.md#playground)
から Node の検査を使う。CLI の観測と Wasm の観測で同じ期待ファイルを読む。
`wasm-bindgen` 0.2.130 と Node 26.14.0 を使用。

```bash
export inputs="$work/check-wasm"
mkdir -p "$inputs"
PYTHONPATH="$tools" python3 -B - <<'PY'
from pathlib import Path
import os, summaries
for name in summaries.RESULTS:
    summaries.prepare(Path(os.environ["inputs"]), name)
PY
for source in "$inputs"/*.yu; do
    YULANG_CACHE=off "$new/yulang" run "$source" | cmp - "${source%.yu}.out"
done
sed -n '/^node --input-type=module/,/^JS$/p' \
    notes/verification/2026-12-23-statistics-throughput/verification.md > "$work/replay"
test -s "$work/replay"
bash "$work/replay"
```

## 照合した範囲

- `cargo fmt`、単独の計測器の `rustfmt`、`xtask check-graph`、
  ワークスペースと `wasm32-unknown-unknown` の検査が成功した。
  LS と Playground のテスト 15 件、構文の `case_like_labels` 1 件も通った。
- `syntax,pdf,jit,cps-experiment` の対象箇所 48 件に続き、`--lib --tests` で
  118 組、4,119 件が通った。無視指定 35 件のうちフォントが必要な 21 件は
  上の環境を用意して別途実行し、すべて通った。残る 14 件は時間計測用である。
  `syntax,pdf` は 26 組の 2,924 件、`hdf5,pdf,read-streams` は 5 組の 38 件が通った。
  構成間で重なる項目があるため合算しない。
- 型検査 1,181 件（成功 776、失敗 405）と CLI 実行 149 件（成功 96、失敗 53）では
  変更前後の終了コード、標準出力、標準エラーが一致した。
- LS の編集 764 回と問い合わせ 3,811 回で通知・応答が一致した。
  `syntax,pdf` で組み合わせた保存結果の引き渡しは、同時にビルドした CLI、
  時間計測用に別途ビルドした CLI の両方で成功した。
  外部の `wrapper.yu` でも未定義名を 16 回挿入して取り除く 256 回の編集から
  ファイルを閉じるまで、通知が一致した。
- Lean は `lake build --wfail`、`--trust=0` での監査と 24 本の実行例が成功した。
  [RoundedScans](../../../lean/Yulang/RoundedScans.lean) の `unique` は
  `propext` と `Quot.sound`、`translate`、`oneSided`、`lowFits`、`block`、`lanes` は
  これらと `Classical.choice` に依存した。固定した整数の格子上で、
  丸めの中点と刻みが変わる境界を避ける等の前提を置いた結果である。
  Rust の判定がこの前提を満たすことや binary64 全体、機械語の正しさは対象外。
- Rust では対象の指数 1,957 通りの両符号で、CPU に応じて選ぶ実装と
  通常の配列演算を使う実装を逐次計算と照合した。
  中点、補償項の格子の切替え、桁あふれ、非有限値、符号付きゼロ、
  実行されない式に失敗し得る命令がある場合も個別に検査した。
- `ordered.py` は 190 組で 3 成分を照合した。未知名と型不一致の 2 例は
  未使用宣言でも実行前に失敗した。`powers.py` は 432 組、258,336 項で
  両構成の新旧四つの実行ファイルと逐次計算が一致した。
- `candidates.py` は外部ファイルの 7 版と深さの指定 11 通りで成功 70、失敗 7。
  各ビルドで保存の有無にかかわらず、終了状態と両出力の全バイトが一致した。
- 基準版の通常版、変更後の通常版と JIT 版で `compare_fastq.py --plain` が通った。
  CRLF と折り返し、末尾改行なし、上書き防止、別々の境界で読む 1,031 組、
  長さの異なる 257 件と品質値の 94 種類のバイト、失敗時に出力が一部だけ
  公開されないことを調べた。
- [丸め区間の直接照合](stress.rs)は固定した乱数列で 100,000 例、25,637,462 項を検査した。
  符号がそろう列と混ざる列、指数、初期値、長さ、丸めの中点を変えた。
  本体から `Sum` と逐次の更新を取り出し、区間を選択するモジュールを直接読み込む。
  区間検査を通ったのは補償和で 3,642,112 項、単純和で 10,934,656 項。
  逐次経路に戻った場合も含めて全例で 3 成分のビット列が一致した。
  NaN は同一の表現に正規化してから比較した。式の抽出、列の範囲の推論はこの検査の対象外。
- `columns.py` は外部モジュールを書き換える 3 回と、境界を含む 30 本で一致した。
  後者のうち 11 本は意図した失敗である。比較した出力は 69,808,423 バイト、
  診断は 291 バイト。失敗前に書き込んだ内容も含む。
- `equivalence.py --examples` で統計 58 本、バイオ統計 13 本、ファイル 6 本、
  ガイド 133 本、メソッドの組 67 本、束縛 1 本の計 278 本を照合した。
  共有する保存結果、整数の拡張、変換、複数の列、効果、深さを含む個別の検査も通った。
  意図した失敗 4 例を含む 15 例で、基準版、変更後の通常版と JIT 版の
  終了状態と両出力の全バイトが一致した。
- 統計のメソッド 807 件、バイオ統計のメソッド 608 件（433 名）を関数形と照合した。
  バイオ統計のガイド等の検査は 84 件。密・遅延・疎な行列の 5,676 セル、
  絞り込みと重みを含む 9,108 セル、長い軸の分位点 168 件、区間の組 120 件も通った。
- 重み付き中央値の比較では 3,978 通りの並べ替え（73,367 添字）が R と、
  中央値と中央絶対偏差の 23,868 件および両軸の中央値と尺度調整を含む 8,820 件が
  matrixStats と一致した。値が等しい項の順序も含めて R の添字列と比較した。
  比較用に生成した Yulang の入力が変更前後で一致することを確認し、
  47 本を三つの実行ファイルで再実行し、標準出力 841,400 バイトの一致を確かめた。
- 合流した変更についても `YULANG_CACHE=off` で基準版、変更後の通常版と JIT 版を比較した。
  空リストの `fold` で `opt int` の初期値を保つ例は `just 1`、
  局所関数 `next` を内側の関数で使う `map` は `[1]` を返した。
  次の明示的な `Display` がない名前付き構造体の例は全てで
  `Unsupported(FieldTail)` になる。この動作は今回変更していない。

  ```yulang
  struct point { x:int, y:int }
  my p = point { x:1, y:2 }
  say p
  ```

- Playground は Wasm の 11 例と構文回復、UTF-8 の位置、再利用の検査が通った。
  追加の 12 本は CLI と `Playground.rerun` の出力が同じ期待値に一致した。
  続く `Playground.run` は全件で `replayed` が真になり、出力も一致した。
  [Playground の実行](../../../apps/yu-playground/src/lib.rs)は
  CLI のレジスタ実行器の速度比較に含めない。

## 公開型と診断

[型推論の既存の検査](../2026-12-22-inference-costs/cases.py)を再利用した。
`numeric` には今回の 12 本を入れる。`types` は `check --types-full` について
失敗を含めて終了状態と両出力の全バイトを比較する。さらに深さ、ルートの表示、
ホストの指定、外部ファイル、誤った入力を含む `run` を抽出して比較する。

```bash
d="$work/type-comparison"
export YULANG_CACHE=off
mkdir -p "$d"/{numeric,old,new}
cp "$inputs"/*.yu "$d/numeric/"
ln -s "$old/yulang" "$d/old/cli"
ln -s "$new/yulang" "$d/new/cli"
python3 -B notes/verification/2026-12-22-cps-stats.py collect "$d/inputs"
python3 -B "$probes/cases.py" generate "$d"
PYTHONPATH=tools/census python3 -B - "$d" <<'PY'
import sys
from check_types_census import extract
extract(sys.argv[1], migrated=True)
PY
python3 -B "$probes/cases.py" types "$d" "$d/old" "$d/new"
PYTHONPATH="$probes" python3 -B - "$d" <<'PY'
import sys, cases
from collections import Counter
from pathlib import Path
root = Path(sys.argv[1])
def selected(cmd):
    if any(x in cmd for x in ("--host", "--print-roots", "--depth")):
        return True
    return cmd[0] == "run" and len(cmd) == 2 and Path(cmd[1]).parent in (
        root / "user", root / "adversary")
print(Counter(cases.compare(root / "old", root / "new", cmd)
              for cmd in cases.commands(root) if selected(cmd)))
PY
python3 -B "$probes/lsp.py" "${servers[@]}" --retention "$d/user/wrapper.yu"
python3 -B "$probes/lsp.py" "${servers[@]}" --statistics "$d/inputs"
unset YULANG_CACHE
```

引数の情報を再び開く検査では、同じパスのファイルを次の規則で書き換え、
保存を無効にした変更前後の通常版で `check --types-full` と `run --print-roots` を比較した。

- `A` は空、`:int`、`:float`、`:list int` のいずれか、`Z` は空、` as _`、` as z`、
  ` as x` のいずれか。`(xA)Z` と `(xZ)A` のそれぞれを `P` として、
  `(P)`、`((P))`、`((P) as _)` のいずれかで囲んで `Q` を作る。
- 一行目を `our fQ = x` とし、`Z` が ` as z` の場合は右辺を `(x,z)` に置換する。
  二行目を `say: f 21` とし、`:list int` では `21` を `[21]` に置換する。
- 96 通り（異なる入力は 93 本）につき各コマンドで成功 72、失敗 24。
  終了コード、出力、診断の全バイトが一致した。

## 編集後のメモリ

通常のサーバーの RSS にはアロケータの空き領域やファイルのマッピングも含まれる。
[計測用ビルド](live.py)では一時ディレクトリに写した LS の
[アロケータ](live.rs)で、要求されたサイズから解放したサイズを差し引く。
`System` への確保・再確保の失敗は加えない。このビルドの時間は性能値に使わない。
両版とも対応する依存ライブラリをビルド直後にリンクする。
基準版の yu-core だけを別に保存する試みは、依存元を再ビルドした後には
リンクできなかったため、基準版一式を再ビルドした。再ビルドした計測器なしの LS は
元の基準版と実行ファイルの全バイトが一致した。

```bash
YULANG_CACHE=off python3 -B "$probes/lsp.py" "$work/live.before" "$work/live.current" \
    --statistics "$d/inputs" 2> "$work/live.stats"
python3 -B "$v/live.py" report "$d/inputs" "$work/live.stats"
```

統計の例を同じバッファに開き、`say: 0` を末尾に足し、元に戻す。
それぞれの編集で通知、意味トークン、文書シンボルを照合する。
最後の応答を手放して次の要求を読む直前に、残っている量と前回の記録以降の最大値を採取する。
最初の最大値には起動からの確保も含む。二つのプロセスが同じファイルに出力するため、
初期の計測で行が混ざった記録は除外し、一行を一度に書き出して全件を測り直した。

`8224c7740d` を基準にした試作と `6b6b59a134` を基準にした試作では
ガイドの RSS 中央値に差が出た。使用中の要求量が一致しても通常版の常駐量が
増えるかどうかは 1 組だけでは判断できない。両比較でそれぞれ新旧 3 組を追加し、
差の向きとピークを調べた。保存を無効にして六つの LS を開き、
各回の先頭を一つずつずらし、各プロセスの 399 回を個別に集計した。
以下は同じ順序と採取点で RSS を比較するための手順である。

```bash
PYTHONPATH="$probes" YULANG_CACHE=off taskset -c 2,3 \
    python3 -B - "$d/inputs" "${servers[@]}" <<'PY'
from contextlib import ExitStack
from pathlib import Path
from statistics import median
import sys
from lsp import Server

inputs, old, new = map(Path, sys.argv[1:])
path = inputs / "statistics.yu"
with ExitStack() as stack:
    servers = [stack.enter_context(Server(p)) for p in (old, new, new, old, old, new)]
    rss = [[] for _ in servers]
    n = 0
    for src in sorted((inputs / "guide").glob("*.yu")):
        orig = src.read_text()
        for text in (orig, orig+"\nsay: 0\n", orig):
            replies = []
            for i in range(len(servers)):
                j = (n+i) % len(servers)
                s = servers[j]
                result = [s.edit(path, "didChange" if n else "didOpen", n+1, text)]
                for method in ("semanticTokens/full", "documentSymbol"):
                    result.append(s.query("textDocument/"+method, s.ids(path)))
                replies.append(result)
                rss[j].append(s.rss_mib())
            assert all(x == replies[0] for x in replies)
            n += 1
    closed = [s.edit(path, "didClose") for s in servers]
    assert all(x == closed[0] for x in closed)
    for s, data in zip(servers, rss):
        print(median(data), min(data), max(data), s.rss_mib("VmHWM"), s.rss_mib())
PY
```

### 取り込み前に観測した RSS のばらつき

`8224c7740d` に今回の集計・推論の変更と無名関数による行読み取りを加えた試作では、
使用中の要求バイト数が 600 回とも一致した一方、ガイドの RSS 中央値は
104.27 → 143.40 MiB、続くメソッドの組では 151.66 → 196.09 MiB になった。
追加したガイド 399 回の比較を下に示す。各列の単位は MiB。

| 組 | RSS 中央値 旧 → 新 | プロセスのピーク 旧 → 新 | 閉じた後 旧 → 新 |
| --- | ---: | ---: | ---: |
| 1 | 126.46 → 103.74 | 250.53 → 251.89 | 116.21 → 85.24 |
| 2 | 130.98 → 117.88 | 251.69 → 248.20 | 104.16 → 117.88 |
| 3 | 105.16 → 111.79 | 248.23 → 248.10 | 104.16 → 97.17 |

`6b6b59a134` に同じ変更と引数の格納方法の復元を加えた段階でも、
応答後の要求バイト数は 600 回とも一致した。通常のビルドの RSS 中央値はガイドで
116.54 → 217.61 MiB、メソッドの組で 201.70 → 217.55 MiB だった。
こちらも 399 回を 3 組追加した。

| 組 | RSS 中央値 旧 → 新 | プロセスのピーク 旧 → 新 | 閉じた後 旧 → 新 |
| --- | ---: | ---: | ---: |
| 1 | 184.46 → 109.09 | 250.88 → 251.25 | 83.91 → 103.77 |
| 2 | 150.41 → 161.65 | 251.72 → 247.45 | 112.47 → 165.46 |
| 3 | 114.99 → 117.36 | 247.45 → 247.70 | 96.79 → 102.63 |

どちらの追加比較でもガイドの RSS 中央値が増える組と減る組があった。
この結果から増加の原因は特定できない。最終版の測定は[結果の表](README.md#編集を繰り返したときのメモリ)に分けた。

## 標準ファイル操作の再利用

`8224c7740d` と `6b6b59a134` で
`cargo test --locked -p yu-core --features syntax --lib -- rows::library::` を実行すると、
`cached_library_cells_use_the_current_file_and_config_trees` と
`closed_host_interfaces_do_not_reuse_a_different_layout_prefix` が失敗した。
`8224c7740d` に集計と推論の試作を重ねた `syntax,pdf,jit,cps-experiment` でも、
`--lib --tests` で 4,069 件が通り、この 2 件だけが失敗した。

- 検査の前後を記録したところ、`fold_lines` の中の `my read` が局所関数の判断を
  1 件追加していた。この情報はドライバーをまたいで持ち越せない。
  無名関数に変えて `(str, int)` の配置を要素数だけから復元する案も試した。
- この試作を `6b6b59a134` に載せると上の 2 件と追加のパスの検査が失敗した。
  列の格納方法が 4 件に増え、関数本体だけを調べると
  `split_line_block` の仮引数 `pending:list str` を取りこぼした。
  仮引数も記録するとこの 3 件が通った。
- その後、`92ce8f5a2c` が標準の行読み取りをモジュール内の関数の部分適用に変更し、
  仮引数のパターンも本体と同様に記録するようになった。この実装を両版で使う。
  組の保存形式を拡張する試作は取り込まなかった。
  今回追加した検査は同じ `Prelude` で `"/one"` と `"/two"` を順に読み、
  ハンドラーで観測したパスがその都度正しいことを確かめる。

最終版では新旧両方の通常版と JIT 版で、各 10 本を `YULANG_CACHE=off` で照合した。
`check --types-full` と `run --print-roots --depth N`（`N` は 0 から 10 と 128）を実行し、
130 通りの終了状態、標準出力、標準エラーが 4 版で一致した。成功 75 通り、失敗 55 通り。

- 最初の 5 本は `std::io::file::fold_lines p [] (\xs line -> xs + [line])` を使った。
  パス `p` は `std::text::path::of_bytes` と `std::text::str::to_bytes` で絶対パスから作った。
  入力は `o` 65,534 個に `ゆ\nβ\r\n尾` を続けた内容、空ファイル、
  `first\nbad` に不正な 1 バイト `0xff` と改行を続けた内容、存在しないパス、`雪\r\n木\n`。
- 同じ不正な入力を整数 0 から行数を数えながら `say line` で表示した場合、
  失敗時に先頭行の出力だけが残ることも一致した。
- [パスを捕捉する検査](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/library.rs)
  の `/one` と、同じ継続に `(path.show,4)` と `("again",4)` を渡した結果を
  `+` で連結した場合も確かめた。後者は深さが十分な場合に `["/one", "again"]` を返す。
- 残りは行に `int` の注釈を要求した型エラーと、
  `our fold p f = std::io::file::fold_lines p 0 f` の公開型の検査。

## 区間長と判定の予備比較

Rust の [区間処理](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/portable/packed/residual/interval.rs)
と `Sum` を単独で組み込み、128 項、4 レーンに対し、256 項、8 レーン、
両方の変更、失敗の印を 1 から全ビット 1 にする変更を別々に調べた。
20 万行に対し 16 回の実行を束ね、順番を回して 1 組の予熱と 15 組を計測した。
和と補償項のビットを毎回照合した。4 プロセスのうち初回はほかの検査と並行しており、
全ビット 1 の場合に内積と相殺でそれぞれ 1.16 倍と 1.18 倍だった。

追加 3 プロセスでは、同じ変更の倍率は逆数列の和 1.04–1.10、
偏差の二乗和 1.02–1.08、重み付き和 1.03–1.05、逆数列の内積 1.02–1.03、
相殺する和 1.05–1.06。256 項では逆数列の和が 1.09–1.11 倍になったが、
重み付き和と内積では 0.98–1.01 倍だった。8 レーンでは逆数列で減速した。
複数の計算で 1 割以上の改善を再現するという事前の判断基準を満たさず、
区間長とレーン数と印の表現は変えなかった。単独計測なので、これらの倍率は
処理系全体の表には含めていない。

## 用意済みの列の追試

通常版の中央値が伸びた 6 式について、基準版と変更版をプログラムに渡す順序を入れ替えた。
版を実行する順序は交互に変える。`--counts` の計測外の実行を省き、それ以外の条件は
同じである。コマンド中の `baseline` 側が新版になるため、表は元の版の順に戻した。
6 式のうち、今回の中間列の省略を使ったのは `mixed_dot` だけだった。

```bash
python3 -B "$tools/summaries.py" "$new" "$old" --baseline-jit "$bin" --jit "$oldjit" \
    --cpu 8 --pairs 15 --r --prepared --case average --case dot --case permuted_average \
    --case permuted_pairs --case pairs --case mixed_dot > "$work/reverse.jsonl"
```

| 式 | 旧版の中央値（ms） | 新版の中央値（ms） | 新版が短い組 |
| --- | ---: | ---: | ---: |
| `average` | 0.0295 | 0.0306 | 9/15 |
| `dot` | 0.0099 | 0.0089 | 13/15 |
| `permuted_average` | 0.0824 | 0.0856 | 10/15 |
| `permuted_pairs` | 0.6603 | 0.5708 | 12/15 |
| `pairs` | 0.7939 | 0.7643 | 10/15 |
| `mixed_dot` | 0.1558 | 0.1196 | 14/15 |

各版の中央値の比と対ごとの勝敗は別に集計する。2 種類の平均ではどちらの測定でも
旧版の中央値が短い。追試で各組の値を比較すると逆の組の方が多かった。
測定のばらつきから、これらの入力での回帰の有無までは判定できない。

## 計測の範囲と費用

利用者の承認を得て通常の計測枠を拡張した。丸めの影響と中間列の生成を分けるには、
同じ列を用意した後と列の生成を含む区間の比較が必要だった。旧版と新版、通常版と
JIT 版、R と NumPy を同じ入力で比較した。起動では常駐プロセスでの準備、保存なし、
初回の保存、読み出しの差、LS では開いた直後と 1 か所の編集を分けた。
短い集計や初回の推論では 3～7 組の差が実行順や負荷で入れ替わったため 15 組に増やした。
入力サイズを変えて計算量を推定する実験は行っていない。

測定用の親と子プロセスを数える。入力の用意、コンパイラとリンカ、
正しさだけを調べる実行は除く。計測プログラムのビルドを含むスクリプトは
その起動から終了までの時間を記録した。

| 掲載した時間の測定 | 数え方 | プロセス数 | 経過時間（秒） |
| --- | --- | ---: | ---: |
| 用意済みの列 | Python 1、12 式 × Yulang 4、R 1 | 50 | 26.41 |
| 列の生成を含む | Python 1、12 式 × Yulang 4、R 1 | 50 | 22.08 |
| 初回の推論と再利用 | Python 1、常駐 2、3 入力 × 16 組 × 2 版 × 3 通り | 291 | 23.73 |
| 20 万行の別プロセス実行 | Python 1、6 組 × 10 通り | 61 | 2.65 |
| LS の時間 | Python 1、LS 2 | 3 | 11.54 |
| 合計 |  | 455 | 86.41 |


別に確保要求の集計を 2 プロセスで行った。二つのビルドと実行を含むスクリプトは計 15.5 秒。統計の編集を繰り返す検査は
通常版とメモリを計測する版で各 3 プロセス、外部ファイルを編集する検査は 3 プロセスを使った。
外部ファイルの検査と通常版の統計の検査は続けて 1,067 秒、計測用は 1,164 秒。
`8224c7740d` を基準にした RSS の追加検査は 7 プロセスで 1,103 秒。

計測条件の調整や不採用の実装も試した。これらの時間を掲載した中央値には含めない。

- 取り込み前の比較や方式の選別で、記録の残る 14 系列と起動の予備測定、ベクトル演算の比較に 267 プロセスを使った。
  このうち R と NumPy の BLAS をそろえる前の比較は 100 プロセスで約 113 秒。
- 引数ごとに構文木の位置を保持した試作では、初回の検査と LS の比較を 7 組で行い、
  列の生成を含む場合と除く場合、プロセス起動、確保の確認を合わせて 313 プロセス。
  時間の測定は 70.3 秒。編集後の要求サイズが増えたので、位置の表現を変えて再検証した。
- 時間の内訳は `perf` の利用が制限されたため、`SIGPROF` を使って試作と基準版の
  準備処理を 4 プロセスで約 43 秒調べた。行と効果の制約を解く段階には
  `mean.yu` で試作の標本の約 65% が集中していた。重複した呼出し元を含む概数である。
- `7f7d7ef728` を基準にした検査では LS の常駐メモリが増えたため、
  計測器を組み込んで使用中の量を調べた。通常のサーバーと計測用サーバーの
  600 回の編集はそれぞれ 3 プロセスで 1,091 秒と 1,020 秒。
  上の引数の表現の比較は 4 プロセスで約 600 秒。補足としてその 3 版を
  計測用にも作り、外部ライブラリと統計の計 15 本をそれぞれ 3 回編集した。4 プロセスで約 113 秒、45 回とも分類だけの案と基準版の使用中の量は同じだった。
- 行読み取り関数を直す前の `8224c7740d` 上の試作では、確保要求の観測が 1 プロセスでビルドを含めて約 4.4 秒、
  外部ライブラリの編集と通常の統計編集が 6 プロセスで計 820 秒、計測用の編集が 3 プロセスで 838 秒。
- さらに、`8224c7740d` と行読み取りの修正を加えた試作の比較は、確保要求の観測が 2 プロセスでビルドを含めて約 9.3 秒、
  外部ライブラリの編集と通常の統計編集が 6 プロセスで計 1,010 秒、計測用の編集が 3 プロセスで 1,028 秒。
- 仮引数の位置を記録する前の `6b6b59a134` 上の試作で、確保要求の観測に 1 プロセス、ビルドを含めて約 4.2 秒を使った。
- `6b6b59a134` と仮引数の判断を復元する試作の比較は、確保要求の観測が 2 プロセスでビルドを含めて約 16.1 秒、
  外部ライブラリの編集と通常の統計編集が 6 プロセスで計 1,236 秒、計測用の編集が 3 プロセスで 1,212 秒。
  RSS の追加検査が 7 プロセスで 1,673 秒。
- グラフの複製を調べたテストは各比較で 2 プロセス。前段と最終版のビルド・記録を含む所要時間は
  それぞれ 544 秒と 652 秒だった。

- 区間長と判定の比較は 4 プロセスで計約 2 秒。用意済みの列の追試は 26 プロセスで約 21 秒。
- 実行環境の切り替わりで最初の起動測定が中断した。旧版と新版の 4 標本が記録された段階で、
  親と常駐処理を含め少なくとも 15 プロセスを使った。保存先を作り直して起動測定を一から行い、
  完了した系列だけを掲載した。

ほかに作業中の確保位置の確認や計測器の動作確認、途中で打ち切った試行がある。これらの
全起動数・経過時間の完全な記録は残っていない。表の合計は掲載した時間の測定だけを数えた。
