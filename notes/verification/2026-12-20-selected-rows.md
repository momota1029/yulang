# 行番号の選択、複数列の集計と予測の検算

2026-12-20。基点 `f097de5111`。[計画](../plan/2026-12-20-data.md)の
[前段](2026-12-20-row-expressions.md)に続き、表の行番号を返す有限な探索を扱う。
言語の意味は [§3c](../../spec/03c-control.md) と [§5](../../spec/05-effects.md)、
成功順は [標準ライブラリ](../../lib/std/control/nondet.yu) の `branch` と
`reject` の処理による。新しい構文や API は追加していない。

## 使い方と結果

[例 19](../../examples/19_selected_rows.yu) は、訪問数が 10 を超えた行の番号を
`nondet::list` で集めた後、同じ選択に二つの集計を適用する。

```yulang
my rows = nondet::list:
    my i = each (0..<size)
    guard (visits[i] > 10)
    i
```

採用する行番号は 0、2、4。件数と二列の和は `(3, 46, 11)`、積和と差の二乗和は
`(170, 429)` となり、[例 17](../../examples/17_filtered_columns.yu) と
[例 18](../../examples/18_row_expressions.yu) の結果に一致する。
テストでは行番号の配列を作った回数が集計後まで 0、さらに二度表示した後で 1 だった。

[例 20](../../examples/20_holdout.yu) は 8 行のうち先頭の 4 行だけで回帰と分類を学習する。
説明変数、応答、ラベルの三列から、件数、各変数の和、平方和、積和、陽性件数、
陽性の説明変数の合計を一度の `fold` で集計する。係数と評価値は有理数で検算する。

| 対象 | 訓練用 4 行で決める値 | 残りの 4 行での結果 |
| --- | --- | --- |
| 切片付き単回帰 | 切片 2、傾き 3 | 予測 8、14、20、26、平均二乗誤差 1 |
| 近いクラス平均を選ぶ二値分類 | 平均 2 と 6、境界 4、同点はクラス 0 | 予測 0、0、1、1、正解率 1/2 |

評価の応答とラベルだけを予測どおりに変更すると、訓練で決まる五つの値は不変で、
平均二乗誤差は 0、正解率は 1 となる。訓練用の集計は直接走査、分岐と有理数を使う
評価の `fold` は通常の VM で逐次実行し、両方を通して添字配列を作らなかった。
この例では両クラスが存在し、クラス 1 の平均が高く、説明変数の分散が正で、
評価用の行がある。一般の回帰・分類 API やロジスティック回帰は扱っていない。

## 正しさを確かめた範囲

- [SelectedRows](../../lean/Yulang/SelectedRows.lean) の `materialize_eq` は
  有限な行番号に対して純粋な条件による全解列とフィルタ結果の一致を示す。
  `fold_eq` は任意の状態と更新関数で、採用した順の左畳み込みに一致することを示す。
  加算の結合則や交換則は仮定しない。`measure_spec` と `summary_spec` は件数と
  添字の上界を扱う。昇順で走査すると最後の採用行番号の次がこの上界になる。
- [ハンドラの検査](../../crates/yu-core/src/recursive/branch/vm/sum/collect/rows.rs)は
  0 始まりの有限な範囲、一列の読取り、整数または binary64 の比較、行番号の返却、
  二つの節と再開順まで検査する。範囲内のキーをすべて読めるときだけ条件を固定する。
  条件中の追加の出力や可変参照の読取り、短すぎるキー列では通常の処理に戻る。
- [行番号の表現](../../crates/yu-core/src/recursive/branch/vm/lists/selection.rs)は
  不変のキー列の領域を共有し、採用件数と必要な列長を一度の走査で得る。
  [複数列の集計](../../crates/yu-core/src/recursive/branch/vm/sum/filtered/indexed.rs)
  では、配列の長さを確認してから、条件を再評価しつつ採用行だけを同じ順に読む。
  必要な行が欠けていれば途中の合計を公開せず元の命令を実行する。
  通常の添字列に含まれる任意の順序や重複は通常のループが処理する。
- [逐次走査](../../crates/yu-core/src/recursive/branch/vm/lists/walk.rs)では
  次に検索する元の行位置を保持する。連結をまたぐ場合も現在の葉の位置を使う。
  根の同一性と次の論理位置が合わない場合は引き直す。
  ランダムアクセス、表示、途中への再開などで必要になれば添字配列を作って共有する。
- [差分テスト](../../crates/yu-core/src/effect/nominal/syntax/script/word_tests/selection.rs)
  は同じスクリプトで集計と全解列挙の最適化を外して出力と終了結果を比較した。
  全件棄却、1 件のみ、列長不足、整数のあふれ、浮動小数点の順序、連結、
  同じ継続の二度の再開を含む。Rust の命令認識、カーソルの実装、任意の効果と
  Lean の対応全体を証明したわけではない。

## 費用

行数を N、採用件数を K とすると、選択は O(N)、直接集計は固定した式と列数で
O(N + K)。列の選択条件は集計のたびにもう一度走査する。入力列以外の選択用領域は
添字配列を作るまでは O(1) だが、選択が生きている間はキー列の共有元を保持する。
ランダムアクセスなどで配列を作ると O(K) の領域を使う。採用率が低い列を繰り返し
読むときは、最初に行番号を保存する方が安い場合がある。

## 100 万行の実行時間

比較対象は、選択結果を通常のループで読む場合、同じ選択を専用の集計で読む場合、
範囲を直接 `fold` して条件を調べる場合の三つ。専用の集計を維持するだけの差があるかを見た。
[前回の条件付き集計](../../tools/script-time/filtered.yu) と同じ二列で、
0 から 999,999 までの整数と、それぞれに 100 万を加えた整数を並べた。
一列目が 499,999 より大きい行は後半に連続している。毎回
`(500000, 374999750000, 874999750000)` が得られ、行番号配列の作成は 0 回だった。

| 方法 | 中央値 (ms) | 最小–最大 (ms) |
| --- | ---: | ---: |
| 選択後に通常のループで集計 | 205.672 | 193.739–217.464 |
| 選択条件から直接集計 | 8.022 | 7.500–10.099 |
| 範囲に対する条件付き fold | 5.856 | 5.369–7.743 |

最初の二つは同じ選択処理を有効にし、集計の先頭命令だけを切り替えた。
専用集計は中央値の比で 25.6 倍速く、この経路を残した。
三つ目は選択件数をあらかじめ数える必要がない。三組とも三つ目が最速だったが、
二つ目と三つ目の測定範囲は一部重なる。旧版の全解列挙との速度比は測っていない。

Core i7-12700、WSL2 Linux 6.18.58.1、rustc 1.100.1、release、CPU 8。
[比較テスト](../../tools/script-time/README.md) の 1 プロセスで予熱 1 組、
順序を変えた本計測 3 組を実行した。入力列の構築、選択、集計、結果文字列の取得を含む。
起動とコンパイル、命令の切替、期待値の照合を除く。全体は 0.94 秒、ピーク RSS は
34,016 KiB。RSS は全方式を合わせたプロセスの値。別途 Lean のビルドも動いており、
計測直前には同じ CPU を使うジョブがあった。他の選択率、行順、ファイル入力、
回帰と分類の速度、他言語との比較には一般化できない。

## 検査の再現

実装は `211c0455d6`。作業ツリーの隣に専用の出力先を用意した。
release 構成で対象 44 件と別起動の比較 1 件、通常構成で対象 101 件、
結合テスト 30 本の 1,293 件が通った。構成間のテストには重複がある。

```sh
export CARGO_TARGET_DIR="$(dirname "$PWD")/target" CARGO_BUILD_JOBS=3
export CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
run=$(cargo test --locked --release -p yu-core --features syntax --lib -- \
  word_tests::selection:: recursive::branch::vm::lists:: --test-threads=3 2>&1)
bin=$(printf '%s\n' "$run" | sed -n 's@^ *Running unittests src/lib.rs (\(.*\))$@\1@p')
test -x "$bin" || exit 1
/usr/bin/time -f 'wall_s=%e peak_kib=%M' timeout 540 taskset -c 8 "$bin" \
  --ignored --nocapture --test-threads=1 compare_selected_folds
timeout 360 cargo test --locked -p yu-core --features syntax --lib -- \
  word_tests:: arrays:: recursive::branch::vm::lists:: recursive::branch::vm::sum:: \
  recursive::branch::vm::select:: recursive::branch::vm::handlers:: \
  script::centers:: script::rows::library:: script::host::chunk:: --test-threads=3
timeout 860 cargo test --locked -p yu-core --features syntax --no-fail-fast \
  --test script_arrays --test script_file_chunks --test script_lists \
  --test script_list_ports --test script_list_view --test script_text \
  --test script_file_at --test script_file --test script_ambient \
  --test script_weak --test script_rows --test script_surface \
  --test script_casts --test script_imports --test script_modules \
  --test script_layout --test script_handlers --test script_aliases \
  --test script_apply --test union_numbers --test script_resumed_hygiene \
  --test script_reference_annotations --test index_library --test union_index \
  --test list_builder --test list_program --test script_queue \
  --test script_choice --test script_handler_state --test script_order -- --test-threads=3
"$CARGO_TARGET_DIR/debug/yulang" run examples/19_selected_rows.yu
"$CARGO_TARGET_DIR/debug/yulang" run examples/20_holdout.yu
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo check --locked -p yu-core --no-default-features
cargo check --locked -p yu-core --features syntax,jit
(cd lean && export LEAN_NUM_THREADS=4 && lake build --wfail && lake env lean --trust=0 Audit.lean)
```

整形、依存関係、ワークスペース、既定機能なしと JIT 構成のコンパイルを確認した。
二つの例の CLI 出力は変更前の VM とも一致した。追加の検算では Python の
`random.Random(20261220)` で 30 個の小表を生成した。行数 2〜48、整数の二列
（−8〜8、−100〜100）、比較値 −10〜10、比較演算は `<`、`>`、`==` を交替した。
件数・積和・差の二乗和と採用行番号の全 60 行が Python で個別に計算した期待値に一致した。
Rust ワークスペース全体のテストと、JIT 構成の実行テストは行っていない。

Lean の全体ビルドと [公理監査](../../lean/Audit.lean) が通った。
追加した四定理はいずれも `propext` と `Quot.sound` に依存する。
[Lean CI](../../.github/workflows/lean.yml) と同じ `lake env lean --trust=0 --run` の
実行例 24 本もローカルで通った。
