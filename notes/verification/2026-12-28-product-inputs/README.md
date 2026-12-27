# 分岐の合流で循環を調べる条件と型情報の共有

2026-12-28。YuMark の「花とグラフ」と「格子路」で、合流の事前検査における循環判定の回数を
それぞれ 65.43%、62.97% 減らせる条件を確認した。実測した命令数は、型の形をそろえる
`Graph::align_products` で 5.48%、5.30% 減、これを含む `Driver::solve_with` で 1.45%、1.41% 減、
`Prelude::compile_body` で 0.41%、0.36% 減だった。

初版から最終版にかけて、コンパイル本体の命令数はわずかに増えた。対象の照合と `solve_with` の命令数は
両方ともさらに減り、コンパイル中の累計メモリ要求量も初版から約 0.96 MB、0.98 MB 減ったため、最終版を採用した。
既定設定の累計要求量は旧版から 1,453,338 B、1,486,573 B 減った。生存バイト数のピークは変わらなかった。
プロセス全体の最大 RSS の中央値は順に −3.20%、+4.93%。巨大ページを無効にしても格子路の増加は残った（+5.61%）。

既定設定のコンパイル時間の中央値は 206.546 → 194.584 ms、257.035 → 231.384 ms だったが、
新版が短かったのは 6 組中 2 組と 3 組で、ユーザー CPU 時間の中央値は両方で増えた。
システム CPU 時間の変動が大きく、巨大ページを無効にした補足測定では実時間の中央値の変化は +0.16%、+0.22%。
今回の計測では一貫した実時間の短縮を確認できなかった。

## 分岐の合流を調べる範囲

[前回の実原稿](../2026-12-28-propagation/)で `Graph::align_products` は両方とも約 1 億命令を占めた。
[合流点を調べる処理](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/joins.rs)は、
いったん合流点に入る辺を外し、残りの等式から型の形を計算する。構造を持つ入力は別の枝に同じ構造を課さず、
下限として保持する場合がある。この判定で元の辺が変わる頻度を調べた。
[検査対象](../../design/2026-12-22-inference-cost.md)には未使用の宣言も含む。

### 初版

[形の閉包](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/shape.rs)を、等式の処理と循環の判定に分けた。
入力の順序、そこから生じる子の等式の処理順、スプレッドと代表の選び方を保つ。
一時的な計算で元の辺の変更を見送れる場合に、循環の判定を省く。
最終的な閉包では両方を実行する。事前検査の結果を別の推論や編集に持ち越さない。

- 名目型の合流には、従来の積または名目型の入力に加え、構造のある同値類から構造が未確定の同値類への辺が必要になる。
  構造のある同値類にはすでに要求があるため、分離できる辺の行き先は構造が未確定である。
  入力に構造がない場合に分離できるのは、共通の列挙型が上流から伝わる場合だけである。
  その経路で最初に未確定の同値類へ入る辺を調べればよい。二つの条件を満たす辺は別々でもよい。
  どちらかがなければ補助グラフを作らずに戻る。両方があれば、項目の再帰的な比較に入る前に循環を調べる。
- [タプルの長さとレコードを区別する判定](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/joins/fixed_products.rs)は、
  不一致の候補が出たときに循環を調べる。候補を求める `supplied_tree` と `relation` は深さと処理量に上限がある。
  循環を含む入力では旧版より先に候補の計算をする分だけ費用が増え得る。
  循環が見つかった場合はどちらの事前検査でも元の辺を変更せず、後続の診断に任せる。

### 最終版

- 事前検査の間は列挙型などの表を変更しない。そこで `JoinProbe` は型名やレイアウトを含む要素への参照を保持する。
  元の表に項目を追加する本検査と、デフォルト引数のために保存する途中結果は引き続き要素を所有する。
  両方の表現で同じ統合処理と循環検査を使う。
- 合流点の抽出を共通化した。最初の入力元を記録し、それと異なる入力が来たときにのみ、
  分岐の結果かどうかや、構造と上限が未確定かどうかを調べる。これらの条件はこの走査中は変わらない。
  同じ辺の反復だけで合流と判断することはない。

ポート数を P、元の辺数を E、構造から子への辺数を C、列挙型などの表の要素数を V とする。
合流点の抽出はハッシュ表の平均定数時間を仮定して O(P + E)、一時領域は O(P)。
事前検査で省ける循環検査は 1 回あたり O(P + C)、印と経路に O(P) の領域を使う。
型情報の参照表は引き続き O(V) で、要素ごとの複製と破棄が不要になる。
[等式の順序に関する補題](../../../lean/Yulang/ShapeQueue.lean)は今回の省略条件の証明を含まない。

## 合流点の計数

[計数用のスクリプト](inputs.py)で、旧版の別ビルドに計数処理を加えた。[集計](inputs.jsonl)の対象は
「花とグラフ」3,240 バイトと「格子路」3,890 バイトをそれぞれ 1 回処理したときの、閉包に成功した合流の事前検査。
新版の欄は、同じ入力で新版の条件を満たす回数を旧版の検査中に数えたもの。通常の閉包と失敗した事前検査は含まない。
このデバッグビルドの PDF も旧版の release 版と一致した。計時には含めていない。

| 対象 | 花とグラフ | 格子路 |
| --- | ---: | ---: |
| 名目型の合流を調べた回数 | 644 | 655 |
| うち実際に辺を外した回数 | 4 | 4 |
| 外した辺の数 | 14 | 14 |
| 固定長の積の合流を調べた回数 | 111 | 120 |
| うち不一致の候補が出た回数 | 0 | 0 |
| 循環検査の回数（旧版 → 新版） | 755 → 261 | 775 → 287 |
| 循環検査の対象ポート延べ数（旧版 → 新版） | 143,358 → 61,526 | 147,438 → 64,904 |
| 参照に替えた型情報の延べ要素数 | 20,030 | 20,454 |

## 実原稿の命令数

[命令数の記録](profile.jsonl)は `math_pdf --timings --flow` を CPU 12 に固定し、
原稿と版の組ごとに予熱なしで Callgrind を 1 回実行した結果である。
Ir は呼び出し先を含み、入れ子になった処理は重複する。実時間は別に測定した。

| 原稿 | 対象 | 旧版 | 初版 | 最終版 | 旧版比 |
| --- | --- | ---: | ---: | ---: | ---: |
| 花とグラフ | `Graph::align_products` | 97,468,482 | 93,066,048 | 92,128,530 | -5.48% |
| 花とグラフ | `Graph::solve` | 175,404,388 | 170,500,608 | 169,527,818 | -3.35% |
| 花とグラフ | `Driver::solve_with` | 389,503,648 | 384,939,057 | 383,840,237 | -1.45% |
| 花とグラフ | `Prelude::compile_body` | 1,056,594,546 | 1,051,474,048 | 1,052,286,526 | -0.41% |
| 花とグラフ | PDF 作成全体 | 1,360,796,103 | 1,351,577,794 | 1,352,286,138 | -0.63% |
| 格子路 | `Graph::align_products` | 101,945,143 | 97,351,546 | 96,541,477 | -5.30% |
| 格子路 | `Graph::solve` | 184,017,555 | 178,849,644 | 178,085,817 | -3.22% |
| 格子路 | `Driver::solve_with` | 391,927,674 | 387,015,213 | 386,389,066 | -1.41% |
| 格子路 | `Prelude::compile_body` | 1,164,784,719 | 1,159,277,385 | 1,160,595,831 | -0.36% |
| 格子路 | PDF 作成全体 | 1,690,180,835 | 1,675,537,474 | 1,676,755,969 | -0.79% |

## コンパイル中のメモリ

[各プロセスの記録](memory.jsonl)から、THP の設定ごとに 3 組の中央値と最小–最大を示す。一致した値は 1 個だけ記した。
原稿は標準環境の準備後からコンパイル結果を返すまで、編集は初回検査の後から編集結果を返すまでを計数した。
Rust のグローバルアロケータで確保と再確保を数え、累計要求量には再確保後のサイズを加えた。
ピークと終了時の増分は開始時の生存バイト数を引いた。最大 RSS は GNU time が記録したプロセス全体の値で、
計数範囲外の処理やアロケータが保持するページも含む。

### 既定設定

| 対象 | 計測値 | 旧版 | 新版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | 確保と再確保の回数 | 1,227,674 (1,227,545–1,227,675) | 1,226,311 (1,226,165–1,226,423) | -0.11% |
| 花とグラフ | 累計要求量 (B) | 204,744,030 (204,734,764–204,745,288) | 203,290,692 (203,282,200–203,290,705) | -0.71% |
| 花とグラフ | ピークの増分 (B) | 47,818,081 | 47,818,081 | +0.00% |
| 花とグラフ | 終了時の増分 (B) | 27,719,136 | 27,719,136 | +0.00% |
| 花とグラフ | 最大 RSS (KiB) | 97,300 (92,416–99,096) | 94,188 (94,140–94,680) | -3.20% |
| 格子路 | 確保と再確保の回数 | 1,354,317 (1,354,138–1,354,383) | 1,352,621 (1,352,558–1,352,709) | -0.13% |
| 格子路 | 累計要求量 (B) | 242,234,189 (242,231,455–242,237,400) | 240,747,616 (240,746,529–240,753,768) | -0.61% |
| 格子路 | ピークの増分 (B) | 61,175,991 | 61,175,991 | +0.00% |
| 格子路 | 終了時の増分 (B) | 36,594,391 | 36,594,391 | +0.00% |
| 格子路 | 最大 RSS (KiB) | 107,744 (105,756–108,196) | 113,052 (105,748–115,668) | +4.93% |
| 編集 | 確保と再確保の回数 | 2,740 | 2,740 | +0.00% |
| 編集 | 累計要求量 (B) | 699,495 | 699,495 | +0.00% |
| 編集 | ピークの増分 (B) | 377,260 | 377,260 | +0.00% |
| 編集 | 終了時の増分 (B) | 161,479 | 161,479 | +0.00% |
| 編集 | 最大 RSS (KiB) | 36,164 (36,052–36,520) | 36,112 (35,772–36,128) | -0.14% |

### 初版の補足測定

型情報を参照する変更の効果を見るため、初版の確保を同じ既定設定で別途 3 回ずつ調べた。
[各回の記録](initial.jsonl)から中央値と最小–最大を示す。時間は旧版と最終版のみ比較した。

| 対象 | 旧版 | 初版 | 最終版 |
| --- | ---: | ---: | ---: |
| 花とグラフ 累計要求量 (B) | 204,744,030 (204,734,764–204,745,288) | 204,251,519 (204,249,997–204,256,941) | 203,290,692 (203,282,200–203,290,705) |
| 格子路 累計要求量 (B) | 242,234,189 (242,231,455–242,237,400) | 241,727,602 (241,726,073–241,733,280) | 240,747,616 (240,746,529–240,753,768) |

### mimalloc の巨大ページ利用を無効にした補足測定

| 対象 | 計測値 | 旧版 | 新版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | 確保と再確保の回数 | 1,227,879 (1,227,624–1,227,925) | 1,226,254 (1,225,978–1,226,442) | -0.13% |
| 花とグラフ | 累計要求量 (B) | 204,744,205 (204,740,491–204,744,653) | 203,290,084 (203,280,916–203,290,277) | -0.71% |
| 花とグラフ | ピークの増分 (B) | 47,818,081 | 47,818,081 | +0.00% |
| 花とグラフ | 終了時の増分 (B) | 27,719,136 | 27,719,136 | +0.00% |
| 花とグラフ | 最大 RSS (KiB) | 84,508 (84,440–84,628) | 82,804 (82,744–82,976) | -2.02% |
| 格子路 | 確保と再確保の回数 | 1,354,284 (1,354,122–1,354,365) | 1,352,822 (1,352,808–1,352,831) | -0.11% |
| 格子路 | 累計要求量 (B) | 242,235,858 (242,234,215–242,240,669) | 240,750,773 (240,750,360–240,759,327) | -0.61% |
| 格子路 | ピークの増分 (B) | 61,175,991 | 61,175,991 | +0.00% |
| 格子路 | 終了時の増分 (B) | 36,594,391 | 36,594,391 | +0.00% |
| 格子路 | 最大 RSS (KiB) | 96,544 (96,472–96,628) | 101,956 (101,884–102,140) | +5.61% |
| 編集 | 確保と再確保の回数 | 2,740 | 2,740 | +0.00% |
| 編集 | 累計要求量 (B) | 699,495 | 699,495 | +0.00% |
| 編集 | ピークの増分 (B) | 377,260 | 377,260 | +0.00% |
| 編集 | 終了時の増分 (B) | 161,479 | 161,479 | +0.00% |
| 編集 | 最大 RSS (KiB) | 22,848 (22,716–22,972) | 22,880 (22,864–23,016) | +0.14% |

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
| 既定 | 花とグラフ | 206.546 (163.742–261.808) | 194.584 (175.227–235.017) | -5.79% | +21.217 | 2/6 |
| 既定 | 花とグラフ ユーザー CPU | 172.183 (162.902–205.742) | 176.951 (168.315–201.154) | +2.77% | +3.924 | 1/6 |
| 既定 | 花とグラフ システム CPU | 5.002 (0.000–83.120) | 17.648 (3.885–56.545) | +252.83% | +7.082 | 2/6 |
| 既定 | 格子路 | 257.035 (191.602–408.171) | 231.384 (187.842–299.658) | -9.98% | -17.728 | 3/6 |
| 既定 | 格子路 ユーザー CPU | 192.101 (171.383–218.308) | 197.950 (187.764–229.743) | +3.05% | +8.553 | 2/6 |
| 既定 | 格子路 システム CPU | 67.072 (8.841–193.096) | 37.526 (0.000–72.170) | -44.05% | -29.787 | 3/6 |
| 既定 | 編集 | 0.471 (0.425–0.525) | 0.445 (0.425–0.465) | -5.64% | -0.025 | 4/6 |
| 既定 | 編集前の初回検査 | 10.556 (10.265–11.576) | 10.630 (9.924–12.046) | +0.70% | +0.051 | 3/6 |
| 無効 | 花とグラフ | 188.435 (164.669–241.057) | 188.737 (172.594–215.014) | +0.16% | -2.809 | 4/6 |
| 無効 | 花とグラフ ユーザー CPU | 176.112 (152.496–214.718) | 171.769 (162.988–205.912) | -2.47% | -3.907 | 3/6 |
| 無効 | 花とグラフ システム CPU | 7.976 (0.000–30.687) | 7.889 (4.162–36.256) | -1.10% | +6.516 | 2/6 |
| 無効 | 格子路 | 188.437 (174.176–227.799) | 188.845 (166.234–232.016) | +0.22% | +7.487 | 2/6 |
| 無効 | 格子路 ユーザー CPU | 177.315 (169.014–184.618) | 183.030 (166.233–205.167) | +3.22% | +9.864 | 1/6 |
| 無効 | 格子路 システム CPU | 11.928 (0.000–27.743) | 5.808 (0.000–24.139) | -51.31% | -0.254 | 3/6 |
| 無効 | 編集 | 0.435 (0.328–0.527) | 0.433 (0.346–0.560) | -0.50% | -0.008 | 3/6 |
| 無効 | 編集前の初回検査 | 10.352 (9.729–10.921) | 10.257 (9.786–11.161) | -0.92% | +0.124 | 2/6 |

## 比較条件

基準は `1fd4cbe0d8`。初版は `fdedf8caf0..b2a4f3005a`、最終版は `fdedf8caf0..dbcaa58ed9` の
`crates/yu-core/src` の差分を同じ基準に載せて比較した。ビルド開始後に追加したテストは release 版に含まれない。
公開時は並行作業を含む `fdedf8caf0` に載せ直し、差分の一致を検査した。並行作業の変更後の実時間は未計測。
実時間とメモリは CPU 8 に固定した。
開始前に CPU 8 と 9 の負荷が 4 秒連続で各 15% 以下であり、全体の負荷が 5.2 コアを下回ることを確認した。

命令計測、時間計測、確保計数を分け、原稿と編集の結果を版ごとに別プロセスで比較するため、了承済みの拡張枠内で
155 起動、計時 600 秒を上限とした。実績は 119 起動（Callgrind 6、Python 5、時間計測の子 24、メモリ計測の子 42 と GNU time 42）、計時合計 145.931 秒。
ビルド、正しさの検査、負荷待ち、集計は含めない。計測データには時間の系列番号 `trial=1`、メモリの組番号 `sample=1..3` と
THP の設定（`default` または `off`）を付けた。

## 回帰検査

計測用の 3 版で、143 入力の構文木イベント 353,332 件、診断 87 件、回復 64 件を含む出力がバイト単位で一致し、
位置のテスト 3 件も成功した。型や診断範囲を含む 8 ケース、連続編集の受理と棄却各 192 件、
編集後の実行結果、両原稿のコンパイル結果、HTML、PDF が一致した。
`tools/census/yumark_graphics.py` で小数の座標、スコープ、ラベル、更新と回復を検査した。

計測基準に今回の変更を加えた作業ツリーで、下記の単体テスト 464 件、`script_rows` 1,111 件、
その他の結合テスト 39 組 1,077 件に成功した。合計 2,652 件成功、失敗 0 件、無視 15 件。
書式、依存関係、ワークスペースおよび既定機能を外した `yu-core` のチェックに成功した。
ワークスペースの検査では `typeset/tex_symbols.rs` の `letter`、計測用の `math_pdf` のビルドでは
`scene/array.rs` と `scene/graphic.rs` に未使用の警告が出た。いずれも変更対象外。
ワークスペース全体のテストと Lean のビルドは実施していない。

- [合流の照合](joins.rs)では左右 11 種ずつの枝と 8 種の使い方を組み合わせた。
  3 版で受理した 482 例の型と実行結果、棄却した 486 例の診断と範囲が一致した。
  [演算子 192 例](../2026-12-28-propagation/expressions.rs)と[局所的な注釈 192 例](../2026-12-28-expression-walks/signatures.rs)も照合した。
- 2 個の葉と 2 個の列挙型からなる自己辺のない有向グラフ 4,096 通りで、合流点、代表、型名、子の番号と
  循環の判定を調べた。型情報を複製した従来の閉包と参照した閉包を比較した。
  別の場所に循環があるとき、通常なら分離する名目型とタプルの辺がそのまま残ることも検査した。

```bash
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 YULANG_CACHE=off
check_script() {
  cargo test --offline --locked -p yu-core --features syntax,pdf --no-fail-fast "$@" --test-threads=2
}
check_script --lib -- recursive::branch:: recursive::graph:: script::effects:: script::rows:: script::bindings:: script::word_tests:: script::tree_tests:: syntax::surface:: script::editor::
check_script --test script_rows --
check_script --test recursive --test recursive_case --test script_apply --test script_blocks \
  --test script_bind --test script_handler_state --test script_operation_callbacks --test script_resumed_hygiene \
  --test script_escape --test script_order --test script_nested_columns --test script_aliases \
  --test script_errors --test junction --test callbacks --test script_shape_diagnostics \
  --test script_partial_annotations --test script_patterns --test script_pairs --test script_ranked_fields \
  --test script_reference_annotations --test script_stored_arrows --test script_lists --test script_list_ports \
  --test script_list_view --test script_poly --test script_weak --test script_casts \
  --test script_choice --test script_handlers --test script_families --test script_text --test script_surface --test script_modules \
  --test yumark_chapters --test typeset --test script_incremental --test union_index --test index_library --
cargo fmt --check
cargo xtask check-graph
cargo check --offline --workspace --locked
cargo check --offline --locked -p yu-core --no-default-features
```

組版の並行変更を含む `848cf8652e` に今回の差分を加えた版では、上記の書式・依存関係と 2 種類の `cargo check` を再検査し、
以下の単体テスト 92 件と組版・章の結合テスト 83 件が成功した。上の成功件数には重ねて数えていない。

```bash
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 YULANG_CACHE=off
cargo test --offline --locked -p yu-core --features syntax,pdf --no-fail-fast --lib -- \
  script::rows::graph:: script::rows::shape:: --test-threads=2
cargo test --offline --locked -p yu-core --features syntax,pdf --no-fail-fast \
  --test typeset --test yumark_chapters -- --test-threads=2
```

その後、リスト・型別名・`any` の変更を含む `fdedf8caf0` の上に同じ差分を適用した公開版で、
書式・依存関係、両方の `cargo check` と上の単体テスト（92 件）を再検査した。
以下の結合テスト 4 組 1,241 件も成功した。原稿のバイト比較は基準を固定した 3 版で、実時間はそのうちの旧版と最終版で測った。

```bash
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 YULANG_CACHE=off
cargo test --offline --locked -p yu-core --features syntax,pdf --no-fail-fast \
  --test script_rows --test script_aliases --test script_lists --test script_reference_annotations \
  -- --test-threads=2
```

## 実行時に残る複製

同じ最終版の Callgrind 記録で、[仮想機械のスロット](../../../crates/yu-core/src/recursive/branch/vm.rs)の
`clone` 呼び出しも数えた。格子路では 1,029,281 回のうち `Rc<[Slot]>` の構築から 505,232 回、
[局所変数の復元](../../../crates/yu-core/src/recursive/branch/vm/handlers/locals.rs)から 498,576 回だった。
これはコンパイル時間に含まれない実行側の調査候補。インライン化された呼び出しは独立には数えられない。
次の集計を再現手順の作業用ディレクトリ `$w` で行える。

```bash
python3 -B - "$w/paths-after.cg" <<'SLOTS'
from collections import Counter
from pathlib import Path
import re, sys
lines = Path(sys.argv[1]).read_text().splitlines()
names = dict(re.findall(r"^c?fn=\((\d+)\) (.+)$", "\n".join(lines), re.M))
calls = Counter()
for line in lines:
    if line.startswith("fn=("):
        caller = names[line[4:].split(")", 1)[0]]
    elif line.startswith("cfn=("):
        callee = names[line[5:].split(")", 1)[0]]
    elif line.startswith("calls=") and callee.endswith("vm::Slot as core::clone::Clone>::clone"):
        calls[caller] += int(line[6:].split()[0])
print(sum(calls.values()), calls.most_common(2))
SLOTS
```

## 再現手順

検証記録を含むコミットのルートで Bash、Rust 1.100.1、Python 3.14.4、GNU time、binutils、Valgrind 3.26.0、TeX Live を使う。
実測機は Core i7-12700、WSL2（Linux 6.18.58.1 x86_64）、release、mimalloc。
実測では変更後の版を作るときに旧版のビルド先を複製し、`cargo clean --release -p yu-core` の後に再ビルドした。
以下では空のビルド先から作る。比較用ツールは 3 版を Rowan にリンクする。
実行後は作業用の差分だけを外し、各作業ツリーを `git worktree remove` で取り外せる。

```bash
set -eu -o pipefail
ulimit -s 65536
d=$(realpath notes/verification/2026-12-28-product-inputs)
n=notes/verification/2026-12-27-rowan-comparison
w=$(mktemp -d)
export YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
mkdir "$w/fonts"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
  ln -s "$(kpsewhich "$f")" "$w/fonts/$f"
done
sed '/then tree=yu_index_tree; fi/d' "$n/link.sh" > "$w/link.sh"
git worktree add --detach "$w/before" 1fd4cbe0d8
git worktree add --detach "$w/first" 1fd4cbe0d8
git worktree add --detach "$w/after" 1fd4cbe0d8
git diff --binary fdedf8caf0 b2a4f3005a -- crates/yu-core/src | git -C "$w/first" apply
git diff --binary fdedf8caf0 dbcaa58ed9 -- crates/yu-core/src | git -C "$w/after" apply
cd "$w/before"
for version in before first after; do
  (cd "$w/$version" && CARGO_TARGET_DIR="$w/target-$version" cargo build -j 5 \
    --release --locked -p yu-core --features syntax,pdf --example math_pdf)
  bash "$w/link.sh" "$w" "$version"
  dir="$w/target-$version/release/build"
  dep=()
  for folder in "$dir"/*/*/out; do dep+=(-L "dependency=$folder"); done
  rustc --edition 2024 -C opt-level=3 "notes/verification/2026-12-28-expression-walks/signatures.rs" "${dep[@]}" \
    --extern "yu_core=$(find "$dir" -name 'libyu_core-*.rlib' -print -quit)" -o "$w/signatures-$version"
  "$w/signatures-$version" > "$w/$version.signatures"
  cmp "$w/before.signatures" "$w/$version.signatures"
  dir="$w/target-$version/release/build"
  dep=()
  for folder in "$dir"/*/*/out; do dep+=(-L "dependency=$folder"); done
  rustc --edition 2024 -C opt-level=3 "notes/verification/2026-12-28-propagation/expressions.rs" "${dep[@]}" \
    --extern "yu_core=$(find "$dir" -name 'libyu_core-*.rlib' -print -quit)" -o "$w/expressions-$version"
  "$w/expressions-$version" > "$w/$version.expressions"
  cmp "$w/before.expressions" "$w/$version.expressions"
  dir="$w/target-$version/release/build"
  dep=()
  for folder in "$dir"/*/*/out; do dep+=(-L "dependency=$folder"); done
  rustc --edition 2024 -C opt-level=3 "$d/joins.rs" "${dep[@]}" \
    --extern "yu_core=$(find "$dir" -name 'libyu_core-*.rlib' -print -quit)" -o "$w/joins-$version"
  "$w/joins-$version" > "$w/$version.joins"
  cmp "$w/before.joins" "$w/$version.joins"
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
git worktree add --detach "$w/trace" 1fd4cbe0d8
python3 -B "$d/inputs.py" --instrument "$w/trace"
(cd "$w/trace" && CARGO_TARGET_DIR="$w/trace-target" CARGO_PROFILE_DEV_DEBUG=0 cargo build -j 2 \
  --locked -p yu-core --features syntax,pdf --example math_pdf)
for task in graphics paths; do
  (cd "$w/trace" && "$w/trace-target/debug/examples/math_pdf" --flow "examples/yumark_$task/main.yu" \
    "$w/probe-$task.pdf" 2> "$w/probe-$task.txt")
  cmp "$w/probe-$task.pdf" "$w/$task-before.pdf"
done
python3 -B "$d/inputs.py" "$w/"probe-*.txt > "$w/inputs.jsonl"
g=crates/yu-core/src/effect/nominal/syntax/script/rows/graph
git -C "$w/trace" restore -- "$g/joins.rs" "$g/joins/fixed_products.rs"
git worktree remove "$w/trace"
python3 -B - "$w" > "$w/profile.jsonl" <<'PROFILE'
from pathlib import Path
import json, sys
for task in ("graphics", "paths"):
    for version in ("before", "first", "after"):
        row = dict(task=task, version=version)
        lines = (Path(sys.argv[1]) / f"{task}-{version}.cg-text").read_text().splitlines()
        for name in ("Graph>::align_products",
                     "Graph>::solve", "Driver>::solve_with", "Prelude>::compile_body", "PROGRAM TOTALS"):
            prefix = {"Graph": "script::rows::graph::", "Driver": "script::"}
            key = prefix.get(name.split(">")[0], "") + name
            line, = (s for s in lines if key + " " in s or s.endswith(key))
            row[name] = int(line.split()[0].replace(",", ""))
        print(json.dumps(row))
PROFILE
wait_for_cpu() {
  python3 -B - <<'PYTHON'
import time
def stamps():
 return [list(map(int,row.split()[1:9])) for row in open('/proc/stat') if row.split()[0] in ['cpu','cpu8','cpu9']]
def load(a,b):
 return [round((sum(y)-sum(x)-y[3]+x[3])/(sum(y)-sum(x))*size,3) for x,y,size in zip(a,b,[20,1,1])]
n=0
for i in range(210):
    a=stamps()
    time.sleep(1)
    used=load(a,stamps())
    n=n+1 if max(used[1:])<=0.15 and used[0]<5.2 else 0
    if n>=4:break
else:raise SystemExit(3)
PYTHON
}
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
wait_for_cpu
time timeout 160 taskset -c 8 python3 -B "$w/memory.py" "$w" > "$w/memory.jsonl"
wait_for_cpu
time timeout 160 taskset -c 8 python3 -B "$n/compare.py" "$w" "default" > "$w/default.jsonl"
cat > "$w/initial-memory.py" <<'FIRSTMEM'
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import sys

sys.path.insert(0, "notes/verification/2026-12-27-rowan-comparison")
from compare import memory

os.environ.pop("MIMALLOC_ALLOW_THP", None)
with TemporaryDirectory() as tmp:
    for reverse in (False, True, False):
        tasks = ("paths", "graphics") if reverse else ("graphics", "paths")
        for task in tasks:
            memory(Path(sys.argv[1]), Path(tmp), task, "first")
FIRSTMEM
wait_for_cpu
time timeout 160 taskset -c 8 python3 -B "$w/initial-memory.py" "$w" > "$w/initial-memory.jsonl"
wait_for_cpu
time timeout 160 taskset -c 8 python3 -B "$n/compare.py" "$w" "off" > "$w/off.jsonl"
sed 's/os.environ.pop("MIMALLOC_ALLOW_THP", None)/os.environ["MIMALLOC_ALLOW_THP"] = "0"/' \
  "$w/memory.py" > "$w/off-memory.py"
wait_for_cpu
time timeout 160 taskset -c 8 python3 -B "$w/off-memory.py" "$w" > "$w/off-memory.jsonl"
python3 -B - "$w" <<'RESULTS'
import json, sys
from pathlib import Path
w = Path(sys.argv[1])
def rows(name):
    return list(map(json.loads, (w / (name + ".jsonl")).read_text().splitlines()))
def save(name, items):
    (w / (name + ".jsonl")).write_text("".join(json.dumps(r) + "\n" for r in items))
data = [dict(r, trial=1) for mode in ("default", "off") for r in rows(mode)]
save("times", data)
save("initial", [dict(r, sample=i//2 + 1, thp="default")
                 for i, r in enumerate(rows("initial-memory"))])
save("memory", [dict(r, sample=i//6 + 1, thp=mode)
                for name, mode in (("memory", "default"), ("off-memory", "off"))
                for i, r in enumerate(rows(name))])
RESULTS
cd - > /dev/null
git diff --binary fdedf8caf0 dbcaa58ed9 -- crates/yu-core/src | git -C "$w/after" apply -R
git diff --binary fdedf8caf0 b2a4f3005a -- crates/yu-core/src | git -C "$w/first" apply -R
git worktree remove "$w/first"
git worktree remove "$w/after"
git worktree remove "$w/before"
```
