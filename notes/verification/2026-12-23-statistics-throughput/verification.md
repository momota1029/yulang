# 統計の列演算の再現と検査

[結果と適用範囲](README.md)・[全標本](samples.csv)・[数値実行器の設計](../../design/2026-12-22-cps-runtime.md)

## 版と環境

基準版は `bf91ce2fc13e8a689d377a1ca279e29ed9a28b0e`。
`c0a2a9f884` から `0ce3198da6` までの統計関連 14 コミットと、その後の
行列の重み付き中央値・MAD の順序指定とラベル付き引数の修正を含む。
比較する全ての版で同じ統計ライブラリを使う。
通常版と JIT 版の測定用ソースは `e1faca0c178825dd93d159ae6611abe8eb7271b3`。
その Git ツリーは `77759b455c19e8423aa8ce451536f5a22198cc8c`。
検証記録と列の照合用スクリプトは、この後に追加したものを使う。

- Linux x86-64、WSL2 6.18.58.1、Core i7-12700、rustc 1.100.1、Cranelift 0.135.11。
- Python 3.14.4、NumPy 2.3.5、R 4.5.2、matrixStats 1.5.0、jsonlite 2.0.0。
  R は作業用ディレクトリに展開し、OpenBLAS 0.3.32 の pthread 版を使った。
  シェルから R 本体を `--no-echo --no-restore --vanilla` で実行して
  `Rscript --vanilla` 相当の処理を行った。起動時間にはそのシェルも含む。
- 計測は論理 CPU 8 に固定し、BLAS と OpenMP は各 1 スレッド。共有環境のため
  同じ時間帯の他の処理による周波数、メモリ利用、スケジューリングの変動がある。

## ビルド

以下は測定用ソースのルートで実行する。`base_tree` は基準版を置いた別 worktree、
`work` は空の作業ディレクトリ。テスト用のプロファイル設定は release に適用しない。

```bash
export CARGO_TARGET_DIR="$work/target" CARGO_BUILD_JOBS=4
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export RUST_MIN_STACK=33554432
ulimit -s 65536
old="$work/baseline"
new="$work/default"
native="$CARGO_TARGET_DIR/release"
record=notes/verification/2026-12-23-statistics-throughput
tools=tools/script-time
(cd "$base_tree" && cargo build --locked --release -p yu-core --features syntax,pdf --lib --bin yulang)
cp -a --reflink=auto "$native" "$old"
cargo clean --release -p yu-core
cargo build --locked --release -p yu-core --features syntax,pdf --lib --bin yulang
cp -a --reflink=auto "$native" "$new"
cargo build --locked --release -p yu-core --features syntax,pdf,jit --lib --bin yulang
```

比較用プログラムは [compare.py](../../../tools/script-time/compare.py) から
`rustc --edition 2024 -O` で各版の `libyu_core.rlib` にリンクする。
リポジトリのアロケータを使うため、各 release ディレクトリには対応する
`mimalloc` の rlib が一つだけ必要になる。

## 検査済みプログラムの時間と初回の時間

```bash
args=("$old" "$new" --jit "$native" --cpu 8 --pairs 5)
python3 -B "$tools/summaries.py" "${args[@]}" --counts > "$work/full.jsonl"
python3 -B "$tools/summaries.py" "${args[@]}" --prepared > "$work/prepared.jsonl"
python3 -B "$tools/languages.py" "${args[@]}" > "$work/warmed.jsonl"
python3 -B "$tools/launch.py" "${args[@]}" --case average > "$work/proc.jsonl"

input="$work/pipeline"
python3 -B notes/verification/2026-12-23-bioc-callbacks/inputs.py "$input"
pipe=(python3 -B "$tools/pipeline.py" "$old" "$new" --cpu 8 --pairs 5)
"${pipe[@]}" "$input/mean.yu" "$input/mean.out" > "$work/small.jsonl"
"${pipe[@]}" examples/bioc/views.yu "$input/views.out" > "$work/views.jsonl"
PYTHONPATH="$tools" python3 -B -c 'import languages, sys
from pathlib import Path
languages.prepare(Path(sys.argv[1]))' "$work/svd"
"${pipe[@]}" "$work/svd/wide-and-tall.yu" "$work/svd/wide.out" --register-runs 12 > "$work/wide.jsonl"
"${pipe[@]}" "$work/svd/dense.yu" "$work/svd/dense.out" --register-runs 12 > "$work/dense.jsonl"
"${pipe[@]}" "$input/scalar.yu" "$input/scalar.out" --register-runs 32 > "$work/scalar.jsonl"
```

各組の版の順を交互に反転する。予熱 1 回に続けて 5 組を計測する。
CSV の `group` は上の出力のファイル名に対応する。`warmup_ns` は予熱、
`sample1_ns` から `sample5_ns` は各組の総ナノ秒。中央値と最小・最大は
予熱を除き、`count` で割った 1 回当たりのミリ秒である。`wide` と `dense` の
`count` は 12、`scalar` は 32、他は 1。`small` と `views` の `total` は各標本の準備、
コンパイル、実行、後処理の合計を取ってから中央値を求める。

`summaries.py` は [計測区間の定義](../../../tools/script-time/README.md#統計の列演算を-numpy-と比べる)
に従う。Yulang の各入力で結果の文字列を `0ce3198da6` の期待値と照合する。
行選択の時間測定で読むのは長さ、先頭の値、末尾の重みである。選択した全要素と
その順序は別途 [columns.py](columns.py) で検査する。NumPy は `average`、
`pairs`、`permuted_*` で同じ数値、他は相対誤差 2 × 10⁻¹⁴ 以内を要求する。
この許容幅は比較に使った入力だけに適用する。NumPy の加算順や補償和の有無は
Yulang と異なる。

`--counts` は標本を取り終えた後、別の VM の `Program::observe` を使う。
`grouped` は数値実行器でまとめて処理した反復数であり、複数回走査すれば
入力行数を上回る。そのうち `certified` は範囲や刻みで集計・検査の結果を
確定できた反復、`native` は機械語による反復。残りは通常の数値命令である。
刻みが共通の不規則な列では、部分和を作るために実際の各値を読む。

観測時は呼び出しと末尾呼び出しの回数も記録する。条件の両側で回数が
異なる場合、[変換器](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/lower.rs)
はその条件を一括処理から外す。通常の実行時間を観測時の件数で割ることはできない。
区間ごとの判定を追加する前の開発ビルドで、母分散の両経路の各走査を一時的に
記録した。通常の実行では 6 走査が
範囲または刻みで確定し、観測時には 3 走査だった。差の 3 走査は、
絶対値の最大のものを選ぶ 2 か所と真偽値の畳み込み 1 か所で、それぞれ
先頭 17 行の逐次評価後の 199,983 行に当たる。出力はいずれも `208333333.328125`。
計測に使った release 版にはこのログ出力を含めていない。

## 出力、診断、キャッシュ

```bash
bins=("$old/yulang" "$new/yulang" "$native/yulang")
python3 -B "$record/columns.py" "${bins[@]}"
python3 -B notes/verification/2026-12-23-numeric-traversals/equivalence.py "${bins[@]}" --examples
YULANG_CACHE=off python3 -B tools/stats/check_methods.py "$new/yulang"
YULANG_CACHE=off python3 -B tools/bioc/check_methods.py "$new/yulang"
YULANG_CACHE=off python3 -B tools/bioc/check_guide.py "$new/yulang"
YULANG_CACHE=off python3 -B tools/bioc/compare_medians.py "$old/yulang" --write-yu "$work/reference"
YULANG_CACHE=off python3 -B tools/bioc/compare_medians.py "$new/yulang" --write-yu "$work/median"
YULANG_CACHE=off python3 -B tools/bioc/compare_medians.py "$native/yulang"
diff -qr "$work/reference" "$work/median"
```

新しい照合は正常 19 件、意図したエラー 11 件。3 版で終了コード、標準出力、
標準エラーが全件一致した。基準版の標準出力は計 69,808,423 バイト、標準エラーは
291 バイト。異なる刻み、補償項、非正規化数、符号付きゼロ、添字の重複・逆順、
中間行だけで発生する失敗、使われない除算、ゼロの重みを含めた。
切り出した列どうしで区間の境界が異なる場合と、一つの区間の内部で二次式が
最大になる場合も含む。
さらに外部モジュールの演算を同じファイルで乗算、加算、乗算の順に変更し、
3 版が同じ保存領域を使い各版 2 回ずつ正しい結果を返すことを確かめた。

[前回の照合](../2026-12-23-numeric-traversals/equivalence.py) では、
統計 58 本、Bioc 12 本、ファイル入力 4 本、ガイド 132 例、
メソッド 67 本、束縛 1 本の計 274 本が 3 版で一致した。
ほかに効果・深さ・数値表現などの境界 15 件（意図したエラー 4 件）も一致した。

通常版で統計メソッド 806 件、Bioc メソッド 476 件（312 名）を対応する関数と照合。
Bioc のガイドと API の検査は 58 件が成功し、23 モジュールの 422 関数と
38 個の型・役割を確認した。

[中央値の照合](../../../tools/bioc/compare_medians.py) では 3 版それぞれで
3,972 通りの順列（添字 73,350 件）が R と、中央値と未調整の MAD 7,944 件、
行・列ごとの中央値と調整済み MAD 2,940 件が matrixStats と一致した。
基準版と通常版で照合に使った生成ソースにも差はなかった。

## Rust と Lean

機能構成ごとの合格数を記す。同一テストの別構成での再実行を含む。

| 構成 | 検査 | 合格 | 既定で無効 |
| --- | --- | ---: | ---: |
| 通常 | `cps_runtime` など結合テスト 12 群 | 1,497 | 0 |
| 通常 | ライブラリ内の対象テスト | 272 | 13 |
| 通常 | `cli_cps` | 59 | 0 |
| 通常 | `script_stats` と `script_file_chunks` | 375 + 55 | 0 |
| 通常 | `recursive_case`、`script_patterns`、`script_surface` | 92 | 0 |
| 構文解析 | `case_like_labels` | 1 | 0 |
| JIT と `cps-experiment` | `cli_cps` と `cps_runtime` | 411 | 0 |
| JIT と `cps-experiment` | ライブラリ内の対象テスト | 88 | 2 |

同一のビルド先では、機能構成の異なるテストを順に実行する。
途中の検査では通常版を JIT 版の CLI 検査と同時にビルドしたため、
子プロセスが実行するファイルが入れ替わり、キャッシュの更新時刻と実験版の
8 件が失敗した。順に実行すると全件成功した。

[区間のテスト](../../../crates/yu-core/tests/cps_runtime/exact_columns.rs) では
内部の 1 行が独立した区間になる例を、区間の情報で真偽値が確定する検査に変更した。
出力 `(false, -inf, inf)` は維持した。ゼロの符号だけを調べる場合と、
区間の内部に同じピークがあって境界から分からない二次式の場合には、
短縮が 0 件であることを個別に検査した。

```bash
export CARGO_PROFILE_TEST_DEBUG=0 CARGO_PROFILE_DEV_DEBUG=0
export CARGO_BUILD_JOBS=3
export CARGO_PROFILE_DEV_CODEGEN_UNITS=128 CARGO_PROFILE_TEST_CODEGEN_UNITS=128
base=(cargo test --locked -p yu-core --features syntax,pdf)
jit=(cargo test --locked -p yu-core --features syntax,pdf,jit,cps-experiment)
YULANG_CACHE=off "${base[@]}" --test cps_runtime --test script_escape \
  --test script_handlers --test script_resumed_hygiene --test junction --test fold \
  --test script_modules --test script_reexports --test script_reference_annotations \
  --test script_text --test script_rows --test script_nested_columns -- --test-threads=2
YULANG_CACHE=off "${base[@]}" --lib -- script:: ::vm::sum:: branch::dense:: \
  vm::lists::dense:: --test-threads=2
YULANG_CACHE=off "${base[@]}" --test recursive_case --test script_patterns \
  --test script_surface -- --test-threads=2
cargo test --locked -p yu-syntax --test case_like_labels -- --test-threads=2
"${base[@]}" --test cli_cps -- --test-threads=2
"${jit[@]}" --test cli_cps --test cps_runtime -- --test-threads=2
YULANG_CACHE=off "${jit[@]}" --lib -- ::word_tests:: ::vm::sum:: ::lanes:: ::dense:: \
  --test-threads=2
YULANG_CACHE=off "${base[@]}" --test script_stats --test script_file_chunks -- --test-threads=2
cargo fmt --check
rustfmt --edition 2024 --check tools/script-time/invocations.rs
cargo xtask check-graph
cargo check --workspace --locked
cargo check -p yu-playground --locked --target wasm32-unknown-unknown
```

通常版のライブラリ内テストと同じバイナリを使い、次の 2 件も個別実行して合格した。
既定で無効のうち他の 12 件と JIT の 2 件はそれぞれ別の性能測定で、ここでは省いた。
ワークスペースの全テストは実行していない。

```bash
export LM_MATH="$(kpsewhich latinmodern-math.otf)"
export STIX_MATH="$(kpsewhich STIXTwoMath-Regular.otf)"
export YUMARK_FONTS="$(dirname "$(kpsewhich HaranoAjiMincho-Regular.otf)")"
YULANG_CACHE=off "${base[@]}" --lib -- --ignored --test-threads=1 \
  companion_designs_use_their_own_slots_and_preserve_the_primary_metrics \
  spanning_geometry_notes_and_position_cache_follow_the_panel
```

```bash
cd lean
export LEAN_NUM_THREADS=3
lake build --wfail
lake env lean --trust=0 Audit.lean
for f in $(sed -n 's/^ *lake env lean --trust=0 --run \([a-zA-Z0-9_]*\.lean\) *$/\1/p' ../.github/workflows/lean.yml)
do
    lake env lean --trust=0 --run "$f"
done
```

Lean のビルド、公理監査、CI 指定の実行例 24 本が成功した。
[RegisterCalls](../../../lean/Yulang/RegisterCalls.lean) の追加分の依存公理を
[Audit](../../../lean/Audit.lean) で確認した。

| 補題 | 依存公理 |
| --- | --- |
| `append_selected`、`first_marked`、`final_invariant` | `propext` |
| `gathered_fold`、`certified_prefix`、`invariant_segment`、`lane_sum` | `propext`、`Quot.sound` |
| `index_sum`、`index_square_sum` | `propext`、`Quot.sound`、`Classical.choice` |

核では、検査した一歩の一致、全ての到達状態で成立する範囲、正確な整数単位への
変換などを仮定する。Rust の判定器、binary64 の表現、Cranelift の生成コード、
ソースからの変換全体が前提を満たすことはこの証明に含まない。

## Playground

[配布時のビルド](../../../web/playground/scripts/build-wasm.sh)と同じ
スタックサイズ、`wasm-bindgen` 0.2.130、`--target web` で別の出力先に生成した。
Node 26.14.0 の WebAssembly で [既存の検査](../../../web/playground/scripts/check.mjs)
が成功した。11 本の実行例に加え、構文回復、UTF-8 の位置、再利用と再実行を含む。
12 本の列演算でも `Playground.rerun` の出力を通常版の CLI と照合し、
続く `Playground.run` で同じ結果が再利用された。Playground の実行は
[Script::run](../../../apps/yu-playground/src/lib.rs) であり、CLI の高速化の測定からは外した。

以下は配布時のディレクトリ構成で同じ検査を行う場合の例である。
リポジトリのルートから実行し、例の出力先には空のディレクトリを使う。

```bash
sh web/playground/scripts/build-wasm.sh
node web/playground/scripts/check.mjs
export inputs="$work/web-inputs" new
PYTHONPATH="$tools" YULANG_CACHE=off python3 -B - <<'PY'
from pathlib import Path
import os, subprocess, summaries
folder = Path(os.environ["inputs"])
folder.mkdir()
for name in summaries.RESULTS:
    src, out = summaries.prepare(folder, name)
    actual = subprocess.check_output([Path(os.environ["new"]) / "yulang", "run", src])
    assert actual == out.read_bytes()
PY
node --input-type=module <<'JS'
import { readFileSync, readdirSync } from "node:fs"
import assert from "node:assert/strict"
import { initSync, Playground } from "./web/playground/src/wasm/yu_playground.js"
initSync({ module: readFileSync("web/playground/src/wasm/yu_playground_bg.wasm") })
const p = new Playground()
const read = name => readFileSync(process.env.inputs + "/" + name, "utf8")
const files = readdirSync(process.env.inputs).filter(f => f.endsWith(".yu"))
assert.equal(files.length, 12)
for (const file of files) {
    const src = read(file)
    const answer = JSON.parse(p.rerun(src))
    assert.equal(answer.error, null)
    assert.equal(answer.stdout, read(file.replace(".yu", ".out")))
    const cached = JSON.parse(p.run(src))
    assert.equal(cached.error, null)
    assert.equal(cached.replayed, true)
    assert.equal(cached.stdout, answer.stdout)
}
p.free()
JS
```

## 計測枠と再実行の理由

比較は利用者が拡張を承認した計測枠で行った。次の区別が採用の判断に必要だった。

- 生成済みの入力に対する短縮と、列を作る時間の短縮を分ける。
  規則的な列、割り算のある列、周期の異なる列、入力依存の選択で
  同じ実行器が使える範囲を判別する。
- 通常版と JIT のどちらが各走査を処理するか、新しい VM で機械語を
  用意する費用を含めて比較する。初回の検査、保存結果の再利用、既存の
  高階関数と特異値分解は別の測定で回帰を調べる。
- 重みの同値順と、ラベル付き引数・`case` の修正が順次本流に入ったため、
  基準版にも取り込んで作り直した。変更前後の標本は混ぜていない。

測定用スクリプトを起点に、親と測定用の子プロセスを数えた。
入力作成、コンパイラの子プロセス、正しさだけの検査を除く。
`summaries.py` は 2 × (1 + 12 × 3)、`languages.py` は 1 + 1 + 6 × 3、
`launch.py` は 1 + 6 × 10、`pipeline.py` は 4 × (1 + 2)。
合わせて 1 組の比較に 167 プロセスを使った。
最後の比較では、`warmed` で前の状態に依存する反復の中央値が 14% 増えたため、
`pipeline.py` の 3 プロセスを追加し、32 回ずつまとめた結果でも増加が続くか調べた。
経過時間にはスクリプト中の計測用プログラムのビルドを含めた。

| 用途 | プロセス数 | 経過時間の合計（秒） |
| --- | ---: | ---: |
| 実装方針の選別、加算部分単体、実行器での確認 | 120 | 236.623 |
| 取り込み前の比較 | 167 | 140.625 |
| 中央値の順序指定を取り込んだ比較 | 167 | 150.625 |
| 表に掲載した比較 | 167 | 167.169 |
| `scalar` の再確認 | 3 | 12.142 |
| 合計 | 624 | 707.184 |

ここでは完了した組のログを集計した。統計の取り込み前に中断した約 23 秒の
予備実行、単発の調査、検証用のプログラムの実行は含まない。
比較の途中で追加した 8 要素ずつの加算では、同じ 20 万件を 80 回読む
Rust のループだけで 1 回当たりの中央値が 0.084 ms から 0.043 ms になった。
実行器で同じ変更の直前・直後を比較したときの値を次に示す。
どちらも標本の範囲が重なっており、ループ単体の差がそのまま実行全体に
現れたとは言えない。

| 用意済みの入力 | 変更前の中央値（範囲）、ms | 変更後の中央値（範囲）、ms |
| --- | ---: | ---: |
| permuted_average | 0.209（0.169–0.229） | 0.198（0.164–0.218） |
| permuted_dot | 0.242（0.164–0.309） | 0.228（0.179–0.399） |
