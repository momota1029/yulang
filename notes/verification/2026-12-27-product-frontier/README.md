# 型の照合で演算子の事前検査を再利用する

YuMark の 2 原稿で、`Graph::align_products` の実行命令数は 10.65%、10.16% 減った。
呼び出し元の `Driver::solve_with` では 2.69%、2.87%、コンパイル本体では 0.95%、1.02% 減った。

既定設定のコンパイル時間の中央値は「花とグラフ」で 164.556 → 162.500 ms（1.25% 短縮）、
「格子路」で 170.474 → 164.264 ms（3.64% 短縮）。どちらも 6 組中 5 組で短縮した。
1,024 関数の編集は 0.377 → 0.356 ms（5.44% 短縮、6 組中 4 組）。小さい差で、標本の範囲は重なる。

原稿 1 回あたりの累計確保量は両方とも約 2.1 MB 減った一方、プロセスの最大 RSS の中央値は
それぞれ 2.05%、1.86% 増えた。システム CPU 時間のばらつきと RSS の増加を調べるため、両版とも
mimalloc の透過的な巨大ページ（THP）を無効にして補足測定した。RSS の増加は残り、原因は特定できていない。
この設定では花とグラフが 5.93% 短縮し、格子路は 4.50% 遅くなった。
命令数と累計確保量の削減、既定設定の時間を根拠に採用した。設定をまたぐ一律の時間短縮は確認できていない。

## 何を再利用できるか

[前回](../2026-12-27-row-inference/)の「格子路」では型推論 `Driver::solve_with` の約 29% が
`Graph::align_products` だった。今回も [未使用の宣言を含む検査](../../design/2026-12-22-inference-cost.md)
を行い、[型推論の核](../../../spec/10-inference-core.md)で区別する値の向き、effect 行、残る要求を保つ。
対象は同じ一回の照合内に限り、別の推論や編集に結果を持ち越さない。両版とも構文木は Rowan。

### 演算子を選ぶ前の検査

[演算子の処理](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/operators.rs)では、
演算子が自分の入力の型を決めないよう、演算子の受け手へ入る辺を除いて型の形を調べる。
ここで判明した構造によっては元の辺を下限に移す。
従来の[照合処理](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph.rs)は、
残った辺の列からもう一度すべての形を作っていた。

- 事前検査が成功し、最後に戻す各辺の両端がともに構造のない同値類なら、その結合から子の等式は生じない。
  出る辺がない同値類同士を結んでも、構造をたどる経路に循環はできない。
  レコードの項目や関数から生じた等式を先に解いたとしても、葉の同値関係は同じ等式集合の同値閉包になる。
  有向の値の辺そのものは元の順番で処理する。
- 内部で葉の代表に選ばれる番号は変わり得る。この後の処理が使うのは構造と同値関係。
  子のポート番号、構造を持つ同値類、各葉がどの葉と等しいかを保つ。後で添字などから構造が分かるときは
  追加の等式を通常通り解き、循環も検査する。
- `any` の指定、スプレッド、等価比較のための辺の復元や受け手の選び直しがある場合は再利用しない。
  戻す辺に構造が一つでも見つかれば事前検査の作業領域ごと破棄し、従来の順番で解く。
  デフォルト引数の共通部分を使う処理は従来通り優先する。
- ポート数を P、残った辺数を F とすると、再利用の追加費用は O(F) の走査と、戻す辺の両端の代表探索、
  P ポートの経路圧縮。条件が途中で崩れると、その時点までの探索が解き直しに上乗せされる。
  成功時は構造の表の再生成、全等式の再処理と循環の再検査を省く。

### 循環を調べる経路

[形の検査](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/shape.rs)では、
圧縮した代表の経路を深さ優先で調べる。葉や検査済みの子へ降りず、経路上の代表に戻る場合だけ循環を報告する。
関数では引数を調べた後に戻り値を調べる。項目のイテレータは未読の項目を残して別の構造へ降りるときだけ
別のスタックに保存する。積の入れ子が深いと両方のスタックが伸びる。
子の総数 E、最大の深さ H に対して時間 O(P + E)、印と経路の領域 O(P + H)。
辺を統合するときには、右の代表に構造がなければ親だけを更新する。

[等式の処理順](../../../lean/Yulang/ShapeQueue.lean)の補題が対象とするのはキューの実装。
今回の葉の結合順の変更や循環検査の同値性についての Lean の証明はない。

## 呼び出し回数と命令数

旧版と新版で `math_pdf --timings --flow` を各原稿につき予熱なしで 1 回、CPU 12 に固定して Callgrind で測定した。
対象は `examples/yumark_graphics/main.yu`（3,240 バイト）と `examples/yumark_paths/main.yu`（3,890 バイト）。
[回数](calls.jsonl)は[集計用スクリプト](calls.py)で `calls=` を対象関数ごとに合計した。
`initial_shapes` と `close` の呼び出しが花とグラフで各 280 回、格子路で各 272 回減った。

| 原稿 | 関数 | 旧版の回数 | 新版の回数 |
| --- | --- | ---: | ---: |
| 花とグラフ | `Graph::initial_shapes` | 1,041 | 761 |
| 花とグラフ | `Classes::close` | 2,350 | 2,070 |
| 花とグラフ | `Classes::merge` | 144,234 | 123,490 |
| 格子路 | `Graph::initial_shapes` | 1,090 | 818 |
| 格子路 | `Classes::close` | 2,486 | 2,214 |
| 格子路 | `Classes::merge` | 162,410 | 141,543 |

[命令数](profile.jsonl)は `callgrind_annotate` の対象関数の行から取った呼び出し先を含む Ir。
範囲は重複し、インライン化により計上先が変わり得る。PDF 作成全体は `PROGRAM TOTALS`。
各変更の単独の寄与は分離していない。PDF 作成時間の比較もしていない。

| 原稿 | 対象 | 旧版 | 新版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | `Classes::merge` | 17,743,843 | 13,877,085 | -21.79% |
| 花とグラフ | `Classes::close` | 22,325,845 | 17,024,468 | -23.75% |
| 花とグラフ | `Graph::initial_shapes` | 3,282,628 | 2,265,576 | -30.98% |
| 花とグラフ | `Graph::align_products` | 105,324,084 | 94,106,721 | -10.65% |
| 花とグラフ | `Graph::solve` | 192,787,547 | 181,595,923 | -5.81% |
| 花とグラフ | `Driver::solve_with` | 406,537,055 | 395,600,122 | -2.69% |
| 花とグラフ | `Prelude::compile_body` | 1,095,743,726 | 1,085,290,468 | -0.95% |
| 花とグラフ | PDF 作成全体 | 1,395,806,435 | 1,385,144,395 | -0.76% |
| 格子路 | `Classes::merge` | 19,532,545 | 15,452,168 | -20.89% |
| 格子路 | `Classes::close` | 26,564,293 | 20,428,548 | -23.10% |
| 格子路 | `Graph::initial_shapes` | 3,986,754 | 2,970,005 | -25.50% |
| 格子路 | `Graph::align_products` | 123,678,745 | 111,108,420 | -10.16% |
| 格子路 | `Graph::solve` | 224,121,665 | 211,661,994 | -5.56% |
| 格子路 | `Driver::solve_with` | 431,325,580 | 418,951,312 | -2.87% |
| 格子路 | `Prelude::compile_body` | 1,226,276,032 | 1,213,807,507 | -1.02% |
| 格子路 | PDF 作成全体 | 1,736,758,689 | 1,724,066,760 | -0.73% |

## コンパイル中のメモリ

[各プロセスの記録](memory.jsonl)から、THP の設定ごとに 3 組の中央値と最小–最大を示す。一致した値は 1 個だけ記した。
原稿は標準環境の準備後からコンパイル結果を返すまで、編集は初回検査の後から編集結果を返すまでを計数した。
Rust のグローバルアロケータで確保と再確保を数え、累計要求量には再確保後のサイズを加えた。
ピークと終了時の増分は開始時の生存バイト数を引いた。最大 RSS は GNU time が記録したプロセス全体の値で、
計数範囲外の処理やアロケータが保持するページも含む。

### 既定設定

| 対象 | 計測値 | 旧版 | 新版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | 確保と再確保の回数 | 1,215,055 (1,214,920–1,215,180) | 1,212,795 (1,212,795–1,213,014) | -0.19% |
| 花とグラフ | 累計要求量 (B) | 204,629,139 (204,626,409–204,630,693) | 202,495,094 (202,494,648–202,497,217) | -1.04% |
| 花とグラフ | ピークの増分 (B) | 46,991,699 | 46,991,699 | +0.00% |
| 花とグラフ | 終了時の増分 (B) | 27,352,896 | 27,352,896 | +0.00% |
| 花とグラフ | 最大 RSS (KiB) | 104,296 (104,296–104,312) | 106,432 (106,344–106,580) | +2.05% |
| 格子路 | 確保と再確保の回数 | 1,349,675 (1,349,605–1,349,915) | 1,347,735 (1,347,679–1,347,879) | -0.14% |
| 格子路 | 累計要求量 (B) | 247,419,485 (247,417,590–247,424,521) | 245,277,966 (245,277,741–245,285,656) | -0.87% |
| 格子路 | ピークの増分 (B) | 60,162,536 | 60,162,536 | +0.00% |
| 格子路 | 終了時の増分 (B) | 36,140,071 | 36,140,071 | +0.00% |
| 格子路 | 最大 RSS (KiB) | 116,616 (116,508–116,764) | 118,788 (118,648–124,688) | +1.86% |
| 編集 | 確保と再確保の回数 | 2,739 | 2,739 | +0.00% |
| 編集 | 累計要求量 (B) | 699,071 | 699,071 | +0.00% |
| 編集 | ピークの増分 (B) | 377,108 | 377,108 | +0.00% |
| 編集 | 終了時の増分 (B) | 161,479 | 161,479 | +0.00% |
| 編集 | 最大 RSS (KiB) | 35,872 (35,760–35,964) | 35,764 (35,684–36,012) | -0.30% |

### 巨大ページを無効にした補足測定

| 対象 | 計測値 | 旧版 | 新版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | 確保と再確保の回数 | 1,215,195 (1,215,168–1,215,213) | 1,212,966 (1,212,929–1,213,029) | -0.18% |
| 花とグラフ | 累計要求量 (B) | 204,631,945 (204,628,796–204,633,386) | 202,497,275 (202,495,454–202,499,587) | -1.04% |
| 花とグラフ | ピークの増分 (B) | 46,991,699 | 46,991,699 | +0.00% |
| 花とグラフ | 終了時の増分 (B) | 27,352,896 | 27,352,896 | +0.00% |
| 花とグラフ | 最大 RSS (KiB) | 80,132 (80,116–80,156) | 83,116 (83,016–83,124) | +3.72% |
| 格子路 | 確保と再確保の回数 | 1,349,836 (1,349,633–1,349,859) | 1,347,661 (1,347,653–1,347,934) | -0.16% |
| 格子路 | 累計要求量 (B) | 247,426,900 (247,422,464–247,428,455) | 245,284,890 (245,280,109–245,286,186) | -0.87% |
| 格子路 | ピークの増分 (B) | 60,162,536 | 60,162,536 | +0.00% |
| 格子路 | 終了時の増分 (B) | 36,140,071 | 36,140,071 | +0.00% |
| 格子路 | 最大 RSS (KiB) | 94,692 (94,500–95,140) | 95,212 (94,948–95,256) | +0.55% |
| 編集 | 確保と再確保の回数 | 2,739 | 2,739 | +0.00% |
| 編集 | 累計要求量 (B) | 699,071 | 699,071 | +0.00% |
| 編集 | ピークの増分 (B) | 377,108 | 377,108 | +0.00% |
| 編集 | 終了時の増分 (B) | 161,479 | 161,479 | +0.00% |
| 編集 | 最大 RSS (KiB) | 22,680 (22,616–22,744) | 22,728 (22,496–22,944) | +0.21% |

## 実時間

[時間の全記録](times.jsonl)の単位は ns。表は ms で、各版の中央値（最小–最大）、丸め前の中央値どうしの変化率、
同じ組の差（新版 − 旧版）の中央値、新版が短かった組数を示す。組ごとに先に動かす版を入れ替えた。
1 系列は旧版から始める 1 組のプロセスと、新版から始める 1 組のプロセスを使う。
各プロセスで 1 回予熱（`sample=0`）後に 3 回計測し、計 6 組を得た。
THP は mimalloc の透過的な巨大ページの設定。既定では `MIMALLOC_ALLOW_THP` を環境から外し、無効では `0` を渡した。

原稿は [コンパイル](../2026-12-27-manuscript-compile/compile.rs)の `compile_with_math_literals` だけを測った。
標準環境の準備、実行、フォント処理、HTML・PDF の生成は含まない。
[編集](../2026-12-27-rowan-comparison/edit.rs)は毎回新しいセッションを作り、1,024 関数の原文を検査してから
`f512` の直前に `our extra y = false` と改行を挿入した。再解析 59 バイト、既存 1,024 件を再利用、新規 1 件を解いた。
初回検査と編集の計測区間を分け、型、再利用統計、実行結果を計測範囲外で照合した。

| THP | 処理 | 旧版 | 新版 | 変化率 | 組の差 | 短縮 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 既定 | 花とグラフ | 164.556 (156.537–174.434) | 162.500 (149.216–170.040) | -1.25% | -1.800 | 5/6 |
| 既定 | 花とグラフ ユーザー CPU | 164.490 (151.257–168.768) | 158.290 (145.491–166.048) | -3.77% | -5.120 | 4/6 |
| 既定 | 花とグラフ システム CPU | 0.225 (0.000–8.173) | 3.547 (0.000–11.927) | +1476.44% | +3.322 | 2/6 |
| 既定 | 格子路 | 170.474 (162.132–186.346) | 164.264 (157.788–193.950) | -3.64% | -4.849 | 5/6 |
| 既定 | 格子路 ユーザー CPU | 167.688 (154.866–182.377) | 162.233 (155.628–170.922) | -3.25% | -7.391 | 5/6 |
| 既定 | 格子路 システム CPU | 1.964 (0.000–19.955) | 0.015 (0.000–23.735) | -99.21% | +0.000 | 2/6 |
| 既定 | 編集 | 0.377 (0.320–0.494) | 0.356 (0.309–0.427) | -5.44% | -0.038 | 4/6 |
| 既定 | 編集前の初回検査 | 9.838 (9.005–10.548) | 9.681 (9.105–11.059) | -1.61% | -0.277 | 4/6 |
| 無効 | 花とグラフ | 193.986 (158.617–216.395) | 182.481 (162.124–196.002) | -5.93% | -15.908 | 5/6 |
| 無効 | 花とグラフ ユーザー CPU | 188.805 (154.674–197.853) | 170.285 (162.113–190.414) | -9.81% | -11.379 | 5/6 |
| 無効 | 花とグラフ システム CPU | 4.141 (0.000–23.406) | 5.930 (0.000–16.167) | +43.18% | -0.104 | 3/6 |
| 無効 | 格子路 | 186.764 (180.132–205.468) | 195.168 (179.540–207.491) | +4.50% | +6.413 | 1/6 |
| 無効 | 格子路 ユーザー CPU | 184.665 (172.890–201.318) | 185.611 (175.233–207.393) | +0.51% | +5.081 | 2/6 |
| 無効 | 格子路 システム CPU | 4.015 (0.000–12.031) | 4.149 (0.000–12.114) | +3.35% | +0.121 | 2/6 |
| 無効 | 編集 | 0.460 (0.430–0.526) | 0.439 (0.375–0.638) | -4.64% | -0.028 | 4/6 |
| 無効 | 編集前の初回検査 | 10.403 (9.967–10.516) | 10.647 (9.911–11.465) | +2.34% | +0.275 | 2/6 |

## 比較条件

基準は `f0ba7e59f5`。同じ基準に `7380f02171..4b7bc5f797` の `crates/yu-core/src` の変更を載せた。
計測用の新版を作り始めた後に単体テストを 3 件加えた。
公開前に `7380f02171` に載せ直し、実装とテストの差分が同じことを確認した。
並行作業の組版変更は計測に含めず、公開用の版で下記の回帰検査を再実行した。
実時間とメモリは CPU 8 に固定した。
開始前に CPU 8 と 9 の負荷が 4 秒連続で各 15% 以下であり、全体の負荷が 5.2 コアを下回ることを確認した。

命令計測、時間計測、確保計数を分け、原稿と編集の結果を版ごとに別プロセスで比較するため、了承済みの拡張枠内で
155 起動、計時 600 秒を上限とした。実績は 104 起動（Callgrind 4、Python 4、時間計測の子 24、メモリ計測の子 36 と GNU time 36）、計時合計 80.125 秒。
ビルド、正しさの検査、負荷待ち、集計は含めない。このほかに旧版の調査用ビルドで原稿を各 1 回処理し、
分岐と辺数を調べた。計測データには時間の系列番号 `trial=1`、メモリの組番号 `sample=1..3` と
THP の設定（`default` または `off`）を付けた。

## 回帰検査

計測用の両版で、143 入力の構文木イベント 345,916 件、診断 87 件、回復 64 件を含む出力がバイト単位で一致し、
位置のテスト 3 件も成功した。型や診断範囲を含む 8 ケース、連続編集の受理と棄却各 192 件、
編集後の実行結果、両原稿のコンパイル結果、HTML、PDF が一致した。
`tools/census/yumark_graphics.py` で小数の座標、スコープ、ラベル、更新と回復を検査した。

公開用 `4b7bc5f797` で、下記の単体テスト 433 件、`script_rows` 1,104 件、
その他の結合テスト 37 組 935 件に成功した。合計 2,472 件成功、失敗 0 件、無視 15 件。
書式、依存関係、ワークスペースおよび既定機能を外した `yu-core` のチェックに成功した。
公開用のワークスペースの検査では `typeset/tex_symbols.rs` の `letter`、計測用の `math_pdf` のビルドでは
`scene/array.rs` と `scene/graphic.rs` に未使用の警告が出た。いずれも変更対象外。
ワークスペース全体のテストと Lean のビルドは実施していない。

- 4 つの葉の間の有向辺 12 本の部分集合 4,096 通りを列挙した。レコードの共通項目から生じる等式、
  加算と等価比較の受け手、下限へ移る辺を含め、再利用と先頭からの解き直しを比べた。
  各ポートの積、リストの子、全ポート対の同値関係が一致し、その後にリストの等式を足しても一致した。
- 固定された `any`、リストの加算、等価比較で再利用できない場合も検査した。
- 関数の引数と戻り値、複数のレコード、共有したリストを含む構造で、戻り値と各レコードの残り項目から
  一つずつ循環を作った。既存の 3 頂点の積の全 512 グラフ、深さ 20,000 の関数のテストも実行した。

```bash
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 YULANG_CACHE=off
check_script() {
  cargo test --offline --locked -p yu-core --features syntax,pdf --no-fail-fast "$@" --test-threads=2
}
check_script --lib -- recursive::branch:: recursive::graph:: script::effects:: script::rows:: script::bindings:: script::word_tests:: script::tree_tests::
check_script --test script_rows --
check_script --test recursive --test recursive_case --test script_apply --test script_blocks \
  --test script_bind --test script_handler_state --test script_operation_callbacks --test script_resumed_hygiene \
  --test script_escape --test script_order --test script_nested_columns --test script_aliases \
  --test script_errors --test junction --test callbacks --test script_shape_diagnostics \
  --test script_partial_annotations --test script_patterns --test script_pairs --test script_ranked_fields \
  --test script_reference_annotations --test script_stored_arrows --test script_lists --test script_list_ports \
  --test script_list_view --test script_poly --test script_weak --test script_casts \
  --test script_choice --test script_handlers --test script_families --test script_modules \
  --test yumark_chapters --test typeset --test script_incremental --test union_index --test index_library --
cargo fmt --check
cargo xtask check-graph
cargo check --offline --workspace --locked
cargo check --offline --locked -p yu-core --no-default-features
```

## 再現手順

検証記録を含むコミットのルートで Bash、Rust 1.100.1、Python 3.14.4、GNU time、binutils、Valgrind 3.26.0、TeX Live を使う。
実測機は Core i7-12700、WSL2（Linux 6.18.58.1 x86_64）、release、mimalloc。
実測では新版を作るときに旧版のビルド先を複製し、`cargo clean --release -p yu-core` の後に再ビルドした。
以下では空のビルド先から作る。比較用ツールは両版を Rowan にリンクする。
実行後は作業用の差分だけを外し、各作業ツリーを `git worktree remove` で取り外せる。

```bash
set -eu -o pipefail
ulimit -s 65536
d=$(realpath notes/verification/2026-12-27-product-frontier)
n=notes/verification/2026-12-27-rowan-comparison
w=$(mktemp -d)
export YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
mkdir "$w/fonts"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
  ln -s "$(kpsewhich "$f")" "$w/fonts/$f"
done
sed '/then tree=yu_index_tree; fi/d' "$n/link.sh" > "$w/link.sh"
git worktree add --detach "$w/before" f0ba7e59f5
git worktree add --detach "$w/after" f0ba7e59f5
git diff --binary 7380f02171 4b7bc5f797 -- crates/yu-core/src | git -C "$w/after" apply
cd "$w/before"
for version in before after; do
  (cd "$w/$version" && CARGO_TARGET_DIR="$w/target-$version" cargo build -j 5 \
    --release --locked -p yu-core --features syntax,pdf --example math_pdf)
  bash "$w/link.sh" "$w" "$version"
  "$w/positions-$version"
  for test in cst inspect series; do
    "$w/$test-$version" > "$w/$version.$test"
    cmp "$w/before.$test" "$w/$version.$test"
  done
  echo "$version" | "$w/edit-$version" "$w/edit-$version.report" > /dev/null
  cmp "$w/edit-before.report" "$w/edit-$version.report"
  for task in graphics paths; do
    src="examples/yumark_$task/main.yu"
    dest="$w/$task-$version"
    exe="$w/target-$version/release/examples/math_pdf"
    "$exe" --flow "$src" "$dest.pdf"
    "$exe" --html "$src" "$dest.html"
    echo "$version" | "$w/compile-$version" "$src" "$dest.report" > /dev/null
    for ext in pdf html report; do cmp "$w/$task-before.$ext" "$dest.$ext"; done
    time timeout 90 taskset -c 12 valgrind --tool=callgrind --callgrind-out-file="$dest.cg" \
      "$exe" --timings --flow "$src" "$dest.cg.pdf"
    cmp "$w/$task-before.pdf" "$dest.cg.pdf"
    callgrind_annotate --inclusive=yes --auto=no --threshold=100 "$dest.cg" > "$dest.cg-text"
  done
  python3 -B tools/census/yumark_graphics.py "$w/target-$version/release/examples/math_pdf"
done
python3 -B "$d/calls.py" "$w/"*.cg > "$w/calls.jsonl"
cat > "$w/memory.py" <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import sys

sys.path.insert(0, 'notes/verification/2026-12-27-rowan-comparison')
from compare import memory

os.environ.pop("MIMALLOC_ALLOW_THP", None)
with TemporaryDirectory() as tmp:
    for reverse in (False, True, False):
        versions = ("after", "before") if reverse else ("before", "after")
        for task in ("graphics", "paths", "edit"):
            for version in versions:
                memory(Path(sys.argv[1]), Path(tmp), task, version)
PY
time timeout 160 taskset -c 8 python3 -B "$w/memory.py" "$w" > "$w/memory.jsonl"
for mode in default off; do
  time timeout 160 taskset -c 8 python3 -B "$n/compare.py" "$w" "$mode" > "$w/$mode.jsonl"
done
sed 's/os.environ.pop("MIMALLOC_ALLOW_THP", None)/os.environ["MIMALLOC_ALLOW_THP"] = "0"/' \
  "$w/memory.py" > "$w/off-memory.py"
time timeout 160 taskset -c 8 python3 -B "$w/off-memory.py" "$w" > "$w/off-memory.jsonl"
cd - > /dev/null
git diff --binary 7380f02171 4b7bc5f797 -- crates/yu-core/src | git -C "$w/after" apply -R
git worktree remove "$w/after"
git worktree remove "$w/before"
```
