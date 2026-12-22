# 複合代入、Fold.map と統計の記述例

2026-12-23。基点は `5f1087b68f`。言語上の扱いは [§3c](../../spec/03c-control.md)、
モデル式の相談は [列のレコード](../ideas/2026-12-23-statistical-expressions.md)を参照。

## 検査対象

- 複合代入の左辺の値と添字を右辺に先立って確定する。書き戻しでは同じ参照の別項目や別要素への
  変更を残す。通常の二項演算と同じ型制約、メソッド選択、数値変換を使う。
  参照の別名、ユーザー定義の `run`、文字列の範囲、名前付き引数との区別も検査した。
- 型注釈のない未使用の関数では、通常の `&x = $x + true` も `&x += true` も
  未解決の `Add` 制約を残し得る。試験では両者の推論結果を照合し、呼び出し時の不一致と、
  `int` を明示した場合の定義時の不一致を別々に確認した。
- `Fold.map` は [標準の関数](../../lib/std/data/list.yu)に転送する。空の初期値で
  結果の構造が未確定なら、先頭 1 件と残りのループの処理を生成する。
  コンパイル時にコールバックの変換が増えるが、実行時は空なら 0 回、走査 1 件につき 1 回。
  区間、リスト、同じ項目を複数回渡す構造体、入れ子の結果、再開を確認した。
  `str` や `opt` を直接 `fold` する機能、匿名レコードのリストの列化は今回扱っていない。

## 実行した検査

専用の `CARGO_TARGET_DIR` に `CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0` でビルドした。
以下のテストはフィルターを指定した。異なる実行の対象には重なりがある。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j 3
cargo test --offline --locked -p yu-syntax -j 2 --lib -- --test-threads=2 assignment expression_structural_tails
cargo test --offline --locked -j 3 -p yu-core --features syntax,pdf --test script_rows --test cps_runtime -- --test-threads=3 compound_assignment fold_map fold:: references:: companions:: each::
cargo test --offline --locked -j 2 -p yu-core --features syntax,pdf --test script_rows --test cps_runtime -- --test-threads=2 lists:: standard:: members:: loops::
cargo test --offline --locked -j 3 -p yu-core --features syntax,pdf --test script_stats -- --test-threads=2 stable_order_and_interpolation streaming_groups missing_columns_stay example_programs_need model_data:: survival:: figures:: features::group_indices weights::relative categorical::baseline mixed::balanced nonlinear::nonlinear_callbacks clustering::tied anova:: methods::fit_and_predict
cargo test --offline --locked -j 2 -p yu-core --features syntax,pdf --test script_stats -- --test-threads=2 compact_ids_accept unbalanced_two_way downweighting_and asymmetric_loss bootstrap_fit paired_indices_travel integer_columns_test omit_exposure fixed_seed_can glm_iteration_limits
cargo build --offline --locked -j 2 -p yu-core --features syntax,pdf --bin yulang --example math_pdf
"$CARGO_TARGET_DIR/debug/yulang" notes/ideas/2026-12-23-statistical-expressions.yu
```

- `cargo fmt --check`、依存グラフ検査、ワークスペースの型検査が成功。
  `yu-syntax` では動的演算子との競合、右辺の回復、改行を含む 17 件が成功。
- `cps_runtime` と `script_rows` は順に 19 件と 42 件、次の実行で 89 件と 42 件が成功。
  `script_stats` は 24 件と 10 件が成功。最初の 24 件はリストと他の Fold が
  同じ呼び出し箇所を通る場合の CPS の選択をそろえる前に実行した。
  1,024 件すべてで生存率が 1 の場合、`--depth 64` でも `survival_quantile 0.6` は `nil`。
- 試作の 8 件から 6 件を選択し、係数が `[3.0, 2.0, -2.0, 1.0]` になった。
  名前付き構造体の行を絞る例も実行し、`[(B, 5.0, 1.0)]` を得た。
- [check_figures.py](../../tools/stats/check_figures.py) の `rendered` を上記 2 本のバイナリで実行。
  main、groups、series、pcatools の PDF 計 5 ページと HTML 内の SVG 計 14 図を検査した。
  別途、groups と pcatools を基点と比較した。`pdftoppm -scale-to 1350 -png` による
  全 3 ページの画像が一致し、HTML は編集位置を表す `data-source` を除いて一致した。
- [核の補題](../../lean/Yulang/CompoundAndMap.lean)について `lake env lean --trust=0` で
  `#print axioms` を実行し、両方とも `propext` と `Quot.sound` だけだった。
  対象は解決済みで独立した参照位置と有限の走査列に限る。ソース全体と Rust の対応は未証明。

`lean/` で `LEAN_NUM_THREADS=4 lake build --wfail` と `lake env lean --trust=0 Audit.lean` も成功。
Yulang モジュールの 146,777 宣言が公理の許可リストに適合した。
Rust の全テストと Lean CI の個別の実行例は実行していない。
