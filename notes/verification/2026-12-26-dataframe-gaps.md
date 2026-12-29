# 型付きの列と群での欠損の扱い

[列全体での補完](../../examples/stats/dataframe.md#欠損の長さを測って値を補う) ／ [群や区間での補完](../../examples/stats/dataframe.md#群や区間の中で欠損を補う) ／ [連続区間と累計](2026-12-26-dataframe-runs.md)

## 値の出所と行の対応

[系列](../../lib/std/stats/dataframe.yu)と[群](../../lib/std/stats/frame_groups.yu)は
[欠損の走査](../../lib/std/stats/missing.yu)を共有する。
単独の列では行番号をそのまま使う。群では `g.indices` から群内の位置を元の表の行番号に戻す。
区間に分けた後も各区間を独立に扱うので、ラベルが同じでも別の区間の観測は使わない。
値とマスクの長さ、元の表との行数の一致を先に検査する。行順は呼び出し側でそろえる。

- 引き継ぎの走査が記憶するのは、元の観測の行番号と群内での位置である。補った値を新たな起点にしない。
  逆方向では群内の走査順を逆にする。距離を求めるときは観測行に 0 を置き、起点のない行ではマスクを落とす。
- 連続して欠けた区間を半開区間 `[lo,hi)` とし、`gap_size` はその各行に `hi-lo` を置く。
  `lo > 0` かつ `hi < 群の長さ` のときだけ、`lo-1` と `hi` の観測を結んで補間する。
- `interpolate_at` は座標を元の数値型で検査する。たとえば整数座標 `2^60` と `2^60+1` の差は、
  重みの計算でも 1 のまま保つ。
  `interpolate_rows` は各群の行番号を座標に使う。いずれも端の欠損は補間しない。

座標 `a < t < b` での両端の値を `u`、`v` とすると、分子は `(b-t)*u + (t-a)*v`、分母は `b-a`。
整数は整数のまま、浮動小数点数は [`units`](../../lib/std/stats/numeric.yu) で
2 の −1074 乗の整数倍に直す。座標の共通倍率は分子と分母で相殺する。
値を整数化したときだけ分母にも値の倍率を掛け、`ratio` で最後に浮動小数点数に変換する。
元の浮動小数点の観測はそのまま転記する。整数列を補間した結果には元の観測も浮動小数点数で入る。

既に分けた群の数を `g`、行数を `n` とすると、各操作で調べる位置の総数は `O(n+g)`。
出力と走査用の配列の要素数は `O(n)`。この見積もりに最初の群分けと多倍長整数の桁数に依存する演算時間は含めない。
[格納の回帰検査](../../crates/yu-core/tests/script_stats/bioc_storage.rs)は、256 行を交互に 2 群に分け、
補完後も元の欠損が残ることと、レジスタ実行器の `copied_items` が 8,192 未満であることを検査する。
このカウンタで配列の全割り当て量や実行時間は測れない。

別に、デバッグ版のレジスタ実行器で大きなメモリ確保の回数を調べた。
行番号 0 から 1,024 を時刻と測定値に使い、全行を同じ群に入れた。
512 行の欠損を 1 区間にまとめた場合と 1 行おきに分けた場合で、
`g.gap_size x` と `g.interpolate_at t x` を実行した。
各入力で 1 回の予備実行後に 3 回調べ、回数の最小値・中央値・最大値は次の各欄で一致した。

| 欠損の位置 | 1,025 バイト以上 | うち 8,200 バイト以上 | `copied_items` |
| --- | ---: | ---: | ---: |
| 行番号 257 から 768 まで | 38 | 18 | 10 |
| 奇数の行番号すべて | 32 | 17 | 10 |

この補助検査に限り、Rust の `System` への要求を数える一時的な実行用プログラムを使った。
計数は `program.observe(65536)` の間だけ有効にした。入力の構築と群分けも含め、
`alloc`、`alloc_zeroed`、`realloc` で要求したサイズを使った。8,200 バイトは 8 バイトの要素 1,025 個分に当たる。
この入力では区間ごとに列全体を確保する傾向は見られなかった。小さな確保の回数や Wasm での使用量は未計測である。

## 核での扱い

[`StatisticsDataFrame.lean`](../../lean/Yulang/StatisticsDataFrame.lean) の `Gaps` では
検査済みの 1 群の局所位置を扱う。後ろからの引き継ぎは末尾を位置 0 とする。

- `anchor_none` と `anchor_some` は、そこまでに観測がない場合と最後に観測した位置をそれぞれ特徴付ける。
- `carry_source` は元の観測と上限から転記元を特定する。`carry_zero` は上限 0 の場合を扱う。
  `carry_cell` は既存の `gather` で元の観測だけを取得できることを示す。
- `gap_bounds` は欠損位置を含む区間の全行が欠損であり、すぐ外側には観測があるか群の端に達することを示す。
- `linear_gap` は整数座標で両端の値が同じ整数係数の一次式に従うときの分子の恒等式と、分母の正値性を示す。

[公理監査](../../lean/Audit.lean)で DataFrame の 38 件を照合した。追加の 7 件のうち先の 6 件は
`propext` と `Quot.sound`、`linear_gap` はさらに `Classical.choice` に依存する。
`lake build --wfail`、`lake env lean --trust=0 Audit.lean` と CI の実行例 24 本が通った。
Yulang の配列更新と核の対応、位置の変換を含む処理全体、浮動小数点の丸め、計算量は証明の対象外である。

## 数値と欠損の照合

[比較用スクリプト](../../tools/stats/check_frame_gaps.py)は標準ライブラリだけで実行できる。
`--external` を付けると pandas と R でも欠損の並びを照合する。

- 6 行の観測マスク全 64 通りを交互に並べ、うち 1 群はキーも欠損とする。
  全体を 1 群とする場合、キーごとに分ける場合、各群をさらに前後 3 行ずつに区切る場合の計 1,152 行を比べる。
  10 列は前後からの引き継ぎ、上限 2 での引き継ぎ、前後の観測までの行数、連続する欠損の長さ、
  行番号・整数座標・浮動小数点座標での補間結果である。
- Python では各行から左右の観測を探し直す。補間は `Fraction` で計算し、最後に `float.hex()` で比較する。
  Yulang の整数座標には 2 の 60 乗を加える。参照側はこの平行移動を省くため、小さな差を失わずに重みを計算できる。
- pandas の `ffill`、`bfill`、`interpolate` と、R の `data.table::nafill`、`rle`、`stats::approx` を使う。
  観測が 2 件に満たない群では `approx` を呼ばず、元の列を浮動小数点に変換する。
  欠損と整数値は一致を求め、補間の絶対・相対許容差は各 `1e-13` とする。
- 別の 128 群は両端だけを観測する。最大有限値、非正規化数、符号付きゼロ、丸めの中間点と
  固定した乱数種から作った値を含む。全 384 行の 2 列、計 768 個の結果を符号付きゼロまで含めて
  `Fraction` から丸めた値と照合する。この比較には pandas と R を使わない。

同じ比較用スクリプトで、`std::stats::methods` と `std::stats::missing` を同時に読み込み、
整数、浮動小数点、文字列、真偽値の各系列と群について関数とメソッドを照合した。
引き継ぎと行数の 7 操作を 4 型に、行による補間と 2 種類の座標による補間を数値の 2 型に適用し、
単独列と群を合わせて 68 通りが一致した。

## 型検査で分かったこと

[型と境界の回帰検査](../../crates/yu-core/tests/script_stats/dataframe/gaps.rs)には全行が欠損でも
転記先の系列型、行数の型、補間の戻りの型が変わらないことを含めた。
数値以外を補間に渡すと型検査で止まるが、関数形や群のメソッドでは内部名 `linear_data` や
`axis_for` に対する `Unknown` が出る場合がある。診断の内部名はテストに固定していない。

実装中に、配列と局所関数の組み合わせで次の挙動も確認した。
このコードをファイルに保存し、`yulang check` で検査すると `InconsistentTypes` になる。

```yulang
my abc n =
    my $out:array int = [..((0..<n).map: \_ -> 0)]
    my mark i =
        &out[i] = 77
    mark 0
    $out
say: abc 4
```

`:array int` を外すと通る。配列型を明示したままでも、下の形は `[77, 0, 0, 0]` を出力する。
`gap_lengths` と `linear_gaps` はこの形で `visit_gaps` に更新処理を渡す。
処理系の変更や原因の確定はこの検査の範囲に含めていない。

```yulang
my apply f = f 0
my abc n =
    my $out:array int = [..((0..<n).map: \_ -> 0)]
    apply: \i -> &out[i] = 77
    $out
say: abc 4
```

## 実行例と参照値

[出力の回帰検査](../../crates/yu-core/tests/script_stats/dataframe/examples.rs)は
作業台のラベル 10 行、次の出発 9 行、不等間隔の測定 9 行、短い欠損だけの補間 11 行の CSV を確認する。
不等間隔の測定の期待値には当初、地点 A の 12 分の行が抜けていた。
補間は元の 9 行の順序と行数を保つ。最後の観測は 8 分で、12 分を挟む次の観測がない。
従ってこの行の測定値、行での補間値、時刻での補間値はすべて欠損となる。
この行を補った後、4 例の期待値が元の入力から別に pandas で組み立てた CSV と一致した。

実行例 4 本、ガイドに追加したコード 2 本、欠損の照合用コード 6 本については、
デバッグ版でも `compile_script` からの `run_with_host` とレジスタ実行器の `observe` の出力が一致した。
また、2 台の機械の記録が交互に並ぶ 12 行の表で、一方が稼働、停止、稼働と変化する場合を別に調べた。
機械ごとの `runs` で分け、再開時には時刻を 0 に戻した。再開後の時刻 0 と 3 の値が 8 と 14 なら、
その間の 1 行（時刻 1）は行番号で補うと 11、時刻を使うと 10 となる。
停止前の末尾と停止中の全欠損の区間には補間値が入らなかった。

## 照合の範囲

`ae8c491d78` に今回の変更を加えた状態で、`cargo fmt --check`、`cargo xtask check-graph`、
`cargo check --locked --offline --workspace` が通った。
`script_stats` は新しい 14 件を含む下記の 139 件がすべて通った。対象外の 353 件と
ワークスペース全体のテストは実行していない。

欠損の照合に加え、既存の型付きの表の比較 722 件、
連続区間と累計の比較 144 行、前後の行の比較 180 行が通った。
外部ファイルを読む `airquality.yu`、`iris.yu`、`fit.yu` はネイティブ版で実行した。
[前回の検査](2026-12-26-dataframe-runs.md)と同じ R のデータセットとリポジトリの CSV を使い、
3 本とも保存していた実行結果と一致した。

[ガイドの検査](../../tools/stats/check_guide.py)で公開値 1,246 個、型と role 148 個の記載を調べた。
一括 import と別名を付けた個別 import で公開値を参照でき、ガイド 151 例を実行できた。
[`std::stats::methods` の検査](../../tools/stats/check_methods.py)では 807 メソッドが対応する関数と一致した。
今回追加した 18 関数と各型のメソッドは、前述の 68 通りで別に検査した。

## 再現手順

依存関係を取得した後、リポジトリのルートで実行する。数値の照合には Python 3.14.4、pandas 3.1.2、
R 4.5.2 と data.table 1.17.0 を使った。新しい検査だけを Python の標準ライブラリで実行する場合は、
`check_frame_gaps.py` の `--external` を外す。区間と行のずれの照合には引き続き pandas と R が必要になる。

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
    dataframe:: preparation:: model_data:: responses:: methods:: features:: pairs:: windows:: \
    binary64_compensation_centering_and_scaling complete_pairs_preserve_array_snapshots \
    example_programs_need_no_native_statistics_provider \
    streaming_groups_use_first_appearance_and_exact_keys \
    repeated_row_indices_and_factor_levels_apply_to_new_observations \
    stable_order_and_interpolation_preserve_input_and_ties \
    stable_merges_preserve_ties_across_complete_and_partial_runs \
    missing_columns_stay_aligned_including_final_empty_fields \
    csv_keeps_quoted_separators_line_breaks_and_escaped_quotes \
    bioc_storage::selecting_an_entire_fallback_column_does_not_copy_both_arrays_per_row \
    bioc_storage::ungrouped_offsets bioc_storage::interleaved_group_offsets \
    bioc_storage::interleaved_runs bioc_storage::grouped_and_plain_scans \
    bioc_storage::carrying_across_interleaved_gaps --test-threads=1
python3 -B tools/stats/check_frame_gaps.py "$bin" --write-yu "$out/typed" --external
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

### Playground

[標準出力の比較](../../tools/stats/compare-wasm.mjs)には Node.js 26.14.0、wasm-bindgen 0.2.130 を使う。
上のシェルで作ったファイルを使い、各入力について初回実行（`run`）と再実行（`rerun`）をリリース版 CLI と比較する。
次の 299 本はすべて一致した。

| 対象 | 本数 |
| --- | ---: |
| 外部ファイルを使わない統計の実行例 | 68 |
| 型付きの表の照合用コード（今回の 6 本を含む） | 11 |
| ガイドのコード、一括 import、個別 import | 151 + 2 |
| 既存の 807 メソッドと関数の比較 | 67 |

このほか、引き継ぎ、補間の数値境界、区間ごとの時刻の初期化を調べた一時的な 3 本でも出力が一致した。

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
