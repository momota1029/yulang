# 型付きの表の連続区間と累計

[連続区間と行位置](../../examples/stats/dataframe.md#同じ値が続いた区間ごとに集計する) ／ [群ごとの累計](../../examples/stats/dataframe.md#群や区間ごとに累計を取り直す) ／ [前後の行の比較](2026-12-26-dataframe-offsets.md)

## 行の対応

[区間分割](../../lib/std/stats/frame_groups.yu)では各親の直前の行番号を配列に保存する。
入力順に 1 回走査し、親の最初の行と境界の行に次の番号を割り当てる。ほかの行には同じ親の直前の番号を写す。
親は `g.codes` の番号で区別する。区間のラベルが重複していても、再分割したときに混ざらない。
`runs` は列ごとに観測マスクを先に比べ、両方を観測したときだけ値を元の型で比べる。
`split_before` に渡す真偽値は元の行数だけ必要で、各親の先頭は偽でも区間が始まる。

- `keys` は各区間が始まった順に並ぶ。先頭を選ぶ `first_rows 1` は同じ順で、`last_rows 1` では順序が変わることがある。
- `first_rows k` と `last_rows k` は、`lag` と `lead` の行番号のうち対応先がない位置を選ぶ。先頭・末尾の値が欠損でも行は残る。
- [累計](../../lib/std/stats/series.yu)では、群ごとの状態と結果の配列を確保してから元の順で 1 行ずつ処理する。
  `running_count` は欠損位置にも直前までの件数を出力する。ほかの累計では、その位置の結果は欠損となる。
  [型付きの列](../../lib/std/stats/dataframe.yu)の `scan_present` は観測のある行だけで利用者の関数を呼ぶ。
- 浮動小数点の合計は補償和を使う。平均の計算中に和があふれた群だけ、
  直前の部分和・補償項と現在の値を 2 の −1074 乗の整数倍で表して加算を続ける。
  切り替え前の丸め誤差まで遡って取り除く保証はない。浮動小数点列の合計や整数列の平均が有限の浮動小数点の範囲を超える場合は、
  該当する `running_sum` または `running_mean` が中止する。

行数を n、親の数を p、比較する列数を w とすると、区間番号の割り当てに必要な比較は最大 n × w 回で、
直前の行番号と結果の配列には p + n 個の整数を使う。その後、既存の `grouped_codes` で区間ごとの行番号を作り、先頭の行からキー表を作る。
累計の入力走査は 1 回で、結果とは別に群数分の状態を持つ。文字列の長さ、整数の桁数、利用者の関数の計算量は別に考える。

## 核での扱い

[StatisticsDataFrame.lean](../../lean/Yulang/StatisticsDataFrame.lean) は妥当な行位置を仮定する。
区間内の位置や走査の状態は親ごとに扱う。

| 補題 | 確認した性質 |
| --- | --- |
| `edge_rows` | 群の中で前後に対応する行がないことと、各端からの位置が k 未満であることが同値 |
| `run_head_le`、`same_run` | 区間の先頭は現在位置以前。2 位置で先頭が一致するのは、前の位置の直後から後の位置までに境界がないときに限る |
| `run_code` | 親と区間先頭の位置の組への番号付けが単射なら、番号の一致は親の一致と途中の境界の不在に対応する |
| `scan_prefix` | 任意の位置まで走査したときの各群の状態は、その群の観測値だけを入力順に畳み込んだ結果と等しい |
| `scan_row` | 欠損行ではどの群の状態も変わらず、観測行の出力にはその行の更新が反映される |

[監査](../../lean/Audit.lean)に上記 6 件を加えた。DataFrame の 31 件の依存は
`propext`、`Classical.choice`、`Quot.sound` の範囲だった。
番号付けの単射性を実装から導く証明、配列更新との対応、効果を持つコールバックの評価順、浮動小数点の精度はこのモデルに含めていない。

## 結果と範囲

基点は `2409181530`。Linux x86-64、Rust 1.100.1、Lean 4.35.0、Python 3.14.4。
Lean は `8472db63e6` 上で今回の変更を含めてビルドし、監査と CI 指定の 24 本を実行した。
基点を進めたときに `lean/` と Lean CI の差分がないことを確認した。
処理系の変更を取り込んだ後に CLI、Rust の対象テスト、Playground を検査した。

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --offline --workspace` が通った。
  `script_stats` は下記の範囲で 129 件を実行し、続いて引数と戻り値の型を検査する 2 件を追加して個別に実行した。
  重複のない 131 件がすべて通った。このうち 72 件が `dataframe` で、区間 6 件、累計 8 件、実行例 8 件を含む。
  下記のコマンドでは追加分もまとめて実行できる。ワークスペース全体のテストは実行していない。
- [Python 標準ライブラリでの比較](../../tools/stats/check_dataframe.py)は 722 項目。
  追加した 210 項目は、7 通りのキー選択で隣接比較と群内分割を試し、それぞれ 15 項目を照合した。
  Python 側は親ごとに分割して先頭位置で並べ、各行までの部分列から毎回計算し直す。
  大きな整数、両符号のゼロ、空文字列、文字列の `"NA"` と欠損を含む。
- [pandas と data.table での比較](../../tools/stats/check_frame_runs.py)には pandas 3.1.2、R 4.5.2、data.table 1.17.0 を使用した。
  24 行を ID、表全体の区間、ID 内の区間、複合キー内の区間、時間差で区切った群、その群の中での再分割の 6 通りで処理した。
  各実装について 144 行の区間番号、両端からの位置、行数、観測件数、合計、最小、最大、平均を照合した。
  CSV の丸めを考慮し、平均だけは相対許容誤差 1e-13 とした。[前後の行の比較](../../tools/stats/check_frame_offsets.py)も各 180 行を照合した。
- [実行例の検査](../../crates/yu-core/tests/script_stats/dataframe/examples.rs)では
  [機械](../../examples/stats/state_runs.yu)、[雨](../../examples/stats/rainy_days.yu)、
  [訪問](../../examples/stats/sessions.yu)、[受付](../../examples/stats/queue_lengths.yu)を追加した。
  4 本の計 25 データ行を pandas と R でも別に計算し、CLI 出力は見出しと末尾の改行を含めてテスト内の CSV と一致した。
- [レジスタ実行の検査](../../crates/yu-core/tests/script_stats/bioc_storage.rs)では 256 行を使い、
  区間分割と位置、累計をそれぞれ検査した。リスト連結の左辺でコピーした要素が 8,192 個未満であることを調べる。
  256 個を毎回それまでの先頭からコピーして追加すると 32,640 個になる。時間、総割り当て量、配列全体のコピー数は測っていない。
- 追加した実行例 4 本とガイドのコード 2 本、pandas・R との区間比較用の 1 本、
  整数の精度、浮動小数点の桁あふれ、系列の直接構築、文字列と真偽値を扱う補足の 4 本でも実行経路を比較した。
  11 本とも `run_with_host`（`Host::Preview`）とレジスタ実行の `observe` で標準出力がバイト単位で一致した。
- 補足の検査では、0・1・欠損の長さ 5 の列を全 243 通り作り、各列の 1 行目、次に各列の 2 行目という順で 1,215 行を並べた。
  各列は番号 0〜242 を 3 進数で表し、下位から 1 桁ずつ読み、2 を欠損とした。
  累計の入力は 0 始まりの行番号 i から `(7 × i mod 17) − 8` とし、同じ位置を欠損とした。独自の走査は初期値 1、更新式 `3 × 前回値 + 観測値` とした。
  値の変化、1 の行での分割、その分割後の値の変化の順に、891、567、999 区間になった。
  区間番号、位置、累計、両端から 0〜6 行を選んだ行番号などの 78 ベクトルが Python と一致した。

ガイドの 149 例、1,228 個の公開値、148 個の型と role、既存の `std::stats::methods` の 807 メソッドを確認した。
[型付き系列](../../crates/yu-core/tests/script_stats/dataframe/scans.rs)と
[区間](../../crates/yu-core/tests/script_stats/dataframe/runs.rs)の関数・メソッドの照合は後者の 807 件とは別に行った。
数値用の関数に文字列や真偽値の列を渡すと、エラーに内部メソッド名が表示される場合がある。

## 再現手順

依存関係の取得後にルートで実行する。pandas と R の照合は `check_frame_runs.py` と `check_frame_offsets.py` のみで必要となる。
`check_dataframe.py` の参照実装は Python の標準ライブラリだけを使う。

```sh
set -e
out=$(mktemp -d)
export CARGO_TARGET_DIR="$out/target" CARGO_BUILD_JOBS=1 YULANG_CACHE=off
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
bin="$CARGO_TARGET_DIR/release/yulang"
CARGO_INCREMENTAL=0 cargo build --locked --offline --release -p yu-core --features syntax --bin yulang --lib
cargo fmt --check
CARGO_NET_OFFLINE=true cargo xtask check-graph
cargo check --locked --offline --workspace
cargo test --locked --offline -p yu-core --features syntax,pdf --test script_stats -- \
    dataframe:: preparation:: model_data:: responses:: methods:: features:: windows:: arima:: stationarity:: \
    binary64_compensation_centering_and_scaling complete_pairs_preserve_array_snapshots \
    example_programs_need_no_native_statistics_provider \
    streaming_groups_use_first_appearance_and_exact_keys \
    repeated_row_indices_and_factor_levels_apply_to_new_observations \
    stable_order_and_interpolation_preserve_input_and_ties \
    stable_merges_preserve_ties_across_complete_and_partial_runs \
    pairs:: missing_columns_stay_aligned_including_final_empty_fields \
    csv_keeps_quoted_separators_line_breaks_and_escaped_quotes \
    bioc_storage::selecting_an_entire_fallback_column_does_not_copy_both_arrays_per_row \
    bioc_storage::ungrouped_offsets bioc_storage::interleaved_group_offsets \
    bioc_storage::interleaved_runs bioc_storage::grouped_and_plain_scans \
    --test-threads=1
python3 -B tools/stats/check_dataframe.py "$bin" --write-yu "$out/typed"
python3 -B tools/stats/check_frame_runs.py "$bin" --write-yu "$out/typed"
python3 -B tools/stats/check_frame_offsets.py "$bin" --write-yu "$out/typed"
python3 -B tools/stats/check_guide.py "$bin" --write-yu "$out/guide"
python3 -B tools/stats/check_methods.py "$bin" --write-yu "$out/methods"
(
    cd lean
    lake build --wfail
    lake env lean --trust=0 Audit.lean
    for ex in $(awk '$1=="lake" && $5=="--run" {print $6}' ../.github/workflows/lean.yml)
    do
        lake env lean --trust=0 --run "$ex" || exit 1
    done
)
```

## Playground

Node.js 26.14.0、wasm-bindgen 0.2.130 を使った。
[比較スクリプト](../../tools/stats/compare-wasm.mjs)で、次の 287 本すべてについて
Playground の初回実行（`run`）と再実行（`rerun`）の標準出力がリリース版 CLI と一致した。

| 入力 | 本数 |
| --- | ---: |
| 外部ファイルを必要としない統計の実行例 | 64 |
| 型付きの表の比較用コード | 5 |
| ガイドのコードと公開名・個別 import の検査 | 149 + 2 |
| 807 メソッドと対応する関数の比較用コード | 67 |

上記と同じシェルで実行する。

```sh
CARGO_TARGET_DIR="$out/wasm" CARGO_INCREMENTAL=0 cargo rustc --locked --offline \
    -p yu-playground --target wasm32-unknown-unknown --lib --release -- \
    -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target web --out-dir "$out/pkg" \
    "$out/wasm/wasm32-unknown-unknown/release/yu_playground.wasm"
printf '%s\n' '{"type":"module"}' > "$out/pkg/package.json"
node --max-old-space-size=2048 tools/stats/compare-wasm.mjs "$bin" "$out/pkg"
node --max-old-space-size=2048 tools/stats/compare-wasm.mjs "$bin" "$out/pkg" \
    "$out/typed/"*.yu "$out/guide/"*.yu
node --max-old-space-size=2048 tools/stats/compare-wasm.mjs "$bin" "$out/pkg" "$out/methods/"*.yu
```

外部ファイルを読む `airquality.yu`、`iris.yu`、`fit.yu` は Wasm の比較から除き、ネイティブ版で別に実行した。
R のデータセットとリポジトリの CSV を使い、3 本とも `8472db63e6` 時点の CLI と出力が一致した。
`airquality` の先頭の件数は元の表の 153 行。完全な 111 行のうち 82 行で学習し、29 行で評価した。
R の `lm` と `predict` による係数、RMSE、MAE、最初の予測値と予測区間も照合した。
