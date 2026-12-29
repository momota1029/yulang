# 型付きの表で前後の行を比べる

[使い方](../../examples/stats/dataframe.md#前後の行を比べる) ／ [グループ内の比較](../../examples/stats/dataframe.md#グループごとに前後の行を比べる) ／ [表・結合・派生列の検査](2026-12-26-dataframe.md)

## 対象と境界

[系列と表](../../lib/std/stats/dataframe.yu)の `lag` と `lead` は、出力先ごとに入力行を一つ選ぶ。
範囲外には内部の行番号 `-1` を使い、結合と同じ規則で観測マスクを偽にする。
利用者が `take_rows` に負の添字を渡すと従来どおり中止する。
`row_diff` と `changed` は現在の列と `lag` の両方が観測された位置だけで計算する。
整数の差を求める途中で浮動小数点数に変換しない。

[グループ内](../../lib/std/stats/frame_groups.yu)では、`group_frame` が作る各群の行番号を順にたどる。
群の中で位置が `i` と `i+k` の組について、`lag_within` は後の行に前の行番号を、
`lead_within` は前の行に後の行番号を入れる。群を連結せず、元の位置に結果を返す。
行数は検査する。同じ行数で別の順序の系列を渡しても区別できないため、抽出・整列後は群を作り直す。

群を作った後、正の距離での 1 回の呼び出しは、行数を n、列数を w とすると
行番号の作成に O(n) の時間と領域を使う。表を渡すとその行番号を全列で共有し、O(nw) 個のセルを取り出す。
系列の差・変化判定には前の値とマスクの一時配列も使う。距離 0 では長さを検査した後、行番号を作らず元の入力を参照する。

## 核での扱い

[StatisticsDataFrame.lean](../../lean/Yulang/StatisticsDataFrame.lean) の `offsetRow` は、
一つの群の順序付き行番号列とその中の位置を受け取り、対応する行番号を `Option` で返す。
全体で比較する場合は全行を一群とする。

| 補題 | 確認した範囲 |
| --- | --- |
| `offset_zero` | 距離 0 の両方向の参照は現在位置の参照に等しい |
| `offset_pair` | 両端が列内にある組を前後から相互に参照できる |
| `offset_bounds` | 現在位置が有効なとき、参照先がない条件は前後の境界で決まる |
| `offset_key` | キーの一致で絞った行番号列から得た参照先は同じキーを持つ |
| `compare_offset` | 現在のセルと参照先を `zipPresent` した結果は、両方を観測できたときだけ値を持つ |

[公理監査](../../lean/Audit.lean)でこの 5 件が依存する公理は合計で `propext` と `Quot.sound`。
検証済みの列を仮定する。グループを作る実装、添字の表現、数値演算、Rust の実行全体との対応は証明の範囲外。

## 再現手順

基点は `7e40107465`。Linux x86-64、Rust 1.100.1、Python 3.14.4、Lean 4.35.0。
リポジトリのルートから実行する。Cargo の依存関係は取得済みとする。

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
    dataframe:: preparation:: model_data:: responses:: methods:: features:: windows:: \
    streaming_groups_use_first_appearance_and_exact_keys \
    repeated_row_indices_and_factor_levels_apply_to_new_observations \
    stable_order_and_interpolation_preserve_input_and_ties \
    stable_merges_preserve_ties_across_complete_and_partial_runs \
    pairs:: missing_columns_stay_aligned_including_final_empty_fields \
    csv_keeps_quoted_separators_line_breaks_and_escaped_quotes \
    bioc_storage::selecting_an_entire_fallback_column_does_not_copy_both_arrays_per_row \
    bioc_storage::ungrouped_offsets bioc_storage::interleaved_group_offsets \
    --test-threads=1
python3 -B tools/stats/check_dataframe.py "$bin" --write-yu "$out/typed"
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

整形、依存関係、ワークスペースの検査と、対象を選んだ `script_stats` 102 件が通過した。
このうち [DataFrame の検査](../../crates/yu-core/tests/script_stats/dataframe.rs)は 54 件。
[前後の比較](../../crates/yu-core/tests/script_stats/dataframe/offsets.rs) 9 件では、
空表、1 行の群、同順位の行、重複した行、欠損キー、距離が群より大きい場合、
負の距離、配列長の不一致、要素型の取り違えなどを検査した。ワークスペース全体の全テストは実施していない。

[統計ガイド](../../tools/stats/check_guide.py)の 147 例が通過した。公開値 1,208 個と型・role 148 個の
重複・記載漏れを検査し、82 モジュールの一括取り込みと 84 組の名前指定に成功した。
[メソッドの比較](../../tools/stats/check_methods.py)では既存の 807 件が対応する関数と一致した。

[Lean CI](../../.github/workflows/lean.yml) と同じビルド、監査、実行例 24 件が通過した。
`9b77cd86af` に今回の Lean の変更を加え、既存のビルド結果を再利用しながら
`Yulang.StatisticsDataFrame` を再ビルドして検査した。基点を更新する際に、
`lean/` と `.github/workflows/lean.yml` に上流の差分がないことを確認した。

## 外部実装・実行例との照合

- [表の比較器](../../tools/stats/check_dataframe.py)の 512 項目のうち、新規の 320 項目は
  全体と 7 通りのキー、距離 0、1、2、7、40 の各組に対する 8 本の列。
  38 行の入力で前後の行番号、整数差・小数差・文字列の変化判定とそれぞれの観測マスクを照合した。
  参照値は出力先ごとに群内での順位を検索して求めた。小数差は符号付きゼロまで照合した。
- [外部実装との比較](../../tools/stats/check_frame_offsets.py)には pandas 3.1.2 と
  R 4.5.2 の data.table 1.17.0 を使う。12 行の同じ CSV で全体、単一キー、複合キーの
  3 通りと上の距離 5 通りを組み合わせ、前後の値、差、文字列の変化判定の 4 列がそれぞれ 180 行一致した。
  欠損キーも群に含め、整数と文字列には pandas の欠損を保つ型を指定した。
  全項目を引用した CSV と引用符なしの CSV で、出力がバイト単位で一致した。
- 手元の追加照合では、128 行の表でこの 2 通りの CSV を読み込んだ。文字列と整数の複合キーを使い、
  2 行前と 2 行後の表、整数・小数の差と真偽値・文字列の変化判定、元の表の順に出力した。
  各 CSV の 516 レコード（見出し 4 行を含む）が Python の参照値と一致した。
- [実行例の検査](../../crates/yu-core/tests/script_stats/dataframe/examples.rs)では、
  請求額、等間隔の記録の補間、前日差、状態の継続時間の CSV を見出しから末尾の改行まで照合した。
  別途 pandas と R で同じ入力から求めた結果とも 4 例計 28 行が一致した。
  ガイドの比較表に載せた 5 行 × 5 列の判定・参照値も実行結果と一致した。

## 実行経路

[配列を使う例の回帰検査](../../crates/yu-core/tests/script_stats/bioc_storage.rs)では、
256 行をまとめて処理した場合と交互に並ぶ 2 群に分けた場合にレジスタ VM が選ばれ、
[リスト連結の左辺でコピーした要素数](../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine.rs)が
どちらも既存の上限 8,192 未満だった。全メモリのコピー量や実行時間は測定していない。

[`Prelude::run_selected`](../../crates/yu-core/src/effect/nominal/syntax/script/demand.rs) で
レジスタ VM を優先しても、同じ出力を得るコードが異なる経路を通ることがある。
例えば以下の二つを別々に実行すると、いずれも 0、1、2 が順に出力される。

```yulang
use std::stats::dataframe::*
for k in [0,1,2]: say k
```

```yulang
use std::stats::dataframe::*
my show ks =
    for k in ks: say k
show [0,1,2]
```

前者では `RunTarget::Script`、後者では `RunTarget::Registers` が選ばれた。
表の比較器でもループを関数にまとめる前後で、行番号・集計・結合などの出力 486 行と、
外部比較用の CSV 195 行（見出し 15 行を含む）はそれぞれバイト単位で一致した。
新しい実行例 4 本は `print` で CSV を出力し、いずれもレジスタ VM が選ばれた。

## Playground との照合

Node.js 26.14.0 と wasm-bindgen 0.2.130 を使用した。上で保存した検査入力を同じシェルから渡す。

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
```

[比較器](../../tools/stats/compare-wasm.mjs)で、外部ファイルが不要な統計の実行例 60 本、
表の比較用 4 本、ガイドの 147 例、公開名をまとめて読み込む 2 本の合計 213 本を実行した。
いずれも Playground の `run` と `rerun` でエラーがなく、標準出力がネイティブ版と一致した。
外部ファイルを使う `airquality.yu`、`fit.yu`、`iris.yu` はこの比較から除いた。
別途、上記の 128 行の CSV 2 通りと実行経路の再現例を含む 6 本を開発版の CLI と比較し、
同じく初回と再実行の出力が一致した。
