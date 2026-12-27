# 推論グラフの辺、戻り値の伝播、スクリプトの参照表

2 本の YuMark 原稿で、コンパイル時の累計要求量が 9.96–10.13%、生存バイト数のピークの増分が
8.21–9.33% 減った。到達可能性の検査で実行した命令数は約 48%、戻り値の型の伝播では約 23% 減った。
コンパイル本体全体では約 1% の命令減にとどまる。

既定の実時間の中央値はそれぞれ −0.13%、−0.82% で、安定した時間短縮は確認できなかった。
プロセス全体の最大 RSS は 3.70%、6.80% **増加**した。採用の根拠は計数した処理量と
コンパイル中に必要な領域の削減であり、実行時間と最大 RSS は引き続き課題である。

## 比較範囲

基準は `2fbfa159d1`。並行作業の変更を混ぜず、同じ基準に次の差分を適用して比較した。
公開前に `c37f85a5f6` の上にも載せた。テストの追加を除く実装は、行番号と Git のファイル ID を除いて同じ差分であることを確認した。

- `middle`（`8684409f8a` まで）で、[命令の後続辺](../../../crates/yu-core/src/effect/nominal/syntax/script/effects/graph/edges.rs)と
  [結果の型の伝播](../../../crates/yu-core/src/recursive/branch/shape.rs)に、区間推論で使っている
  [辺の表現](../../../crates/yu-core/src/recursive/graph/edges.rs)を適用した。
  後続が 1 本なら宛先を 1 語で記録し、2 本以上になったときだけ別の配列を使う。重複と順序は保持する。
  エフェクトの処理で加える補助頂点は命令と分け、最初の補助頂点で命令の配列全体が拡張されるのを防いだ。
  後続の最後の 1 本は直接たどり、残りだけを従来と同じ順で積む。
- 型の情報を伝えるとき、ある始点から積まれた仕事はすべて同じ型の形を持つ。
  その始点より下の仕事に戻るまで、宛先番号だけを積んで処理できる。
  名目型の始点は積まれた位置と型を別に記録し、同じ場所への異なる要求も区別する。
  局所変数は記憶領域を先に確保しても、初期化式を検査するまでは参照可能にしない。
  区間推論の前に使い終わった表を解放する。リンク後に `public < signatures.capacity() / 2` なら
  不要な初期化処理の型の領域を返す。この処理には公開分のコピーが発生し得る。
- 中間版ではグラフ構築の命令数が増加した。花とグラフで `Graph::build` から辺の追加を 324,968 回呼び、
  その中から共通の追加処理を 321,689 回呼んでいた。`tuned`（`2a87bc0cb3` まで）で、
  1 本目の書き込みをインライン化し、分岐を追加する処理を分離した。グラフの一時表にはコンパイラ内部の
  命令位置と操作番号だけをキーにして `FxHashMap` を使った。戻り値の型の伝播では、連続したスカラーの始点を
  まとめて処理する。いずれも後入れ先出しの順序、最初に検出する矛盾、型とエフェクトの規則を保つ。
- `after`（`a4c76e4da8` まで）は、[スクリプトの検査](../../../crates/yu-core/src/effect/nominal/syntax/script.rs)を終えた時点で
  リストの辺や型の選択に使った表を解放する。大域環境は CPS への変換に使う場合だけ残す。
  スクリプトの `i` 番目の参照先は必ず `Binding::Value(i)` なので、
  [モジュールの準備](../../../crates/yu-core/src/recursive/branch.rs)に要素数だけ渡し、
  範囲内の参照先を定数時間で求める。格子路では 78,670 件、1,888,080 バイトの表の構築が不要になった。
  空のときは従来どおりモジュールを分割しない。参照先を並べ替える呼び出し元やリストの束縛には明示的な表を使う。

グラフの構築と到達可能性の検査は引き続き頂点数と辺数に対して期待線形時間。
すべての宣言を従来どおり検査する。構文解析、言語仕様、Lean の核は変更していない。

## 重い処理を特定する

[花とグラフ](../../../examples/yumark_graphics/main.yu)（3,240 バイト）と
[格子路](../../../examples/yumark_paths/main.yu)（3,890 バイト）で、原稿ごとに各版を 1 回ずつ計数した。
[4 版の全記録](profile.jsonl)の `before` が旧版。変化率は旧版から最終版まで。

先頭 4 行は 256 バイト以上の成功した確保と再確保のうち、対象関数のアドレスが
glibc のバックトレースで見つかった要求の累計。既存の[計測器](../2026-12-27-small-allocations/sizes.rs)と
[スタックの記録](../2026-12-27-small-allocations/cursor.rs)を[専用スクリプト](trace.py)で一時的に変更した。
戻り先の直前を最大 9 フレームまで調べ、関数の範囲は各実行ファイルのシンボル表から求めた。
インライン化や記録範囲外の呼び出しで漏れる場合がある。
残りの行は Callgrind で計数した `math_pdf --timings --flow` の命令数（Ir）。
呼び出し先を含む行同士は加算できない。

| 原稿 | 対象 | 旧版 | 中間版 | 調整版 | 最終版 | 変化率 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 花とグラフ | グラフ構築の要求量 (B) | 19,753,456 | 5,118,352 | 5,118,352 | 5,118,352 | -74.09% |
| 格子路 | グラフ構築の要求量 (B) | 20,646,880 | 5,149,120 | 5,149,120 | 5,149,120 | -75.06% |
| 花とグラフ | 戻り値の型の伝播の要求量 (B) | 9,931,504 | 3,777,296 | 3,777,296 | 3,777,296 | -61.97% |
| 格子路 | 戻り値の型の伝播の要求量 (B) | 14,568,808 | 4,489,688 | 4,489,688 | 4,489,688 | -69.18% |
| 花とグラフ | `Graph::build` | 20,343,102 | 26,400,237 | 20,349,950 | 20,351,296 | +0.04% |
| 格子路 | `Graph::build` | 21,239,265 | 27,231,677 | 20,966,278 | 20,966,094 | -1.29% |
| 花とグラフ | `Graph::reach` | 13,279,311 | 6,914,348 | 8,036,344 | 6,955,078 | -47.62% |
| 格子路 | `Graph::reach` | 13,642,557 | 7,031,656 | 8,188,813 | 7,070,836 | -48.17% |
| 花とグラフ | `shape::resolve_scoped` | 13,818,594 | 11,707,098 | 10,572,095 | 10,595,874 | -23.32% |
| 格子路 | `shape::resolve_scoped` | 17,557,175 | 14,895,369 | 13,535,243 | 13,560,818 | -22.76% |
| 花とグラフ | `branch::compile::solve` | 83,838,244 | 81,713,936 | 79,466,704 | 78,882,074 | -5.91% |
| 格子路 | `branch::compile::solve` | 112,651,886 | 109,986,340 | 106,713,481 | 106,038,567 | -5.87% |
| 花とグラフ | `Driver::solve_with` | 420,342,963 | 419,978,710 | 419,898,375 | 420,690,496 | +0.08% |
| 格子路 | `Driver::solve_with` | 448,445,408 | 447,903,875 | 448,003,854 | 448,237,579 | -0.05% |
| 花とグラフ | `Prelude::compile_body` | 1,111,118,027 | 1,107,976,864 | 1,100,696,313 | 1,099,767,032 | -1.02% |
| 格子路 | `Prelude::compile_body` | 1,245,973,202 | 1,242,097,039 | 1,234,218,921 | 1,231,955,793 | -1.13% |
| 花とグラフ | PDF 作成全体 | 1,409,404,298 | 1,406,004,171 | 1,399,010,303 | 1,398,130,905 | -0.80% |
| 格子路 | PDF 作成全体 | 1,754,370,319 | 1,750,196,732 | 1,742,606,447 | 1,740,509,707 | -0.79% |

## コンパイル中のメモリ

[各プロセスの記録](memory.jsonl)から、既定設定で 3 組の中央値と最小–最大を示す。一致した値は 1 個だけ記した。
原稿は標準環境の準備後からコンパイル結果を返すまで、編集は初回検査の後から編集結果を返すまでを計数した。
Rust のグローバルアロケータで確保と再確保を数え、累計要求量には再確保後のサイズを加えた。
ピークと終了時の増分は開始時の生存バイト数を引いた。最大 RSS は GNU time が記録したプロセス全体の値で、
計数範囲外の処理やアロケータが保持するページも含む。

| 対象 | 計測値 | 旧版 | 最終版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | 確保と再確保の回数 | 1,218,289 (1,218,208–1,218,385) | 1,216,727 (1,216,650–1,216,801) | -0.13% |
| 花とグラフ | 累計要求量 (B) | 223,164,302 (223,161,165–223,164,712) | 200,940,727 (200,937,784–200,942,553) | -9.96% |
| 花とグラフ | ピークの増分 (B) | 51,152,255 | 46,379,875 | -9.33% |
| 花とグラフ | 終了時の増分 (B) | 29,205,920 | 27,227,264 | -6.77% |
| 花とグラフ | 最大 RSS (KiB) | 106,192 (106,164–108,056) | 110,120 (108,296–110,132) | +3.70% |
| 格子路 | 確保と再確保の回数 | 1,356,583 (1,356,493–1,356,590) | 1,353,731 (1,353,717–1,353,929) | -0.21% |
| 格子路 | 累計要求量 (B) | 270,691,250 (270,686,608–270,691,652) | 243,262,538 (243,246,738–243,264,829) | -10.13% |
| 格子路 | ピークの増分 (B) | 64,630,465 | 59,325,639 | -8.21% |
| 格子路 | 終了時の増分 (B) | 38,303,783 | 35,786,343 | -6.57% |
| 格子路 | 最大 RSS (KiB) | 124,500 (124,496–124,576) | 132,960 (132,860–133,012) | +6.80% |
| 編集 | 確保と再確保の回数 | 2,740 | 2,738 | -0.07% |
| 編集 | 累計要求量 (B) | 698,323 | 697,827 | -0.07% |
| 編集 | ピークの増分 (B) | 379,172 | 376,652 | -0.66% |
| 編集 | 終了時の増分 (B) | 161,607 | 161,479 | -0.08% |
| 編集 | 最大 RSS (KiB) | 35,452 (35,356–35,624) | 35,612 (35,456–35,988) | +0.45% |

## 実時間

[時間の全記録](times.jsonl)の単位は ns。表は ms で、各版の中央値（最小–最大）、丸め前の中央値どうしの変化率、
同じ組の差（候補 − 旧版）の中央値、候補が短かった組数を示す。組ごとに先に動かす版を入れ替えた。
1 系列は旧版から始める 1 組のプロセスと、候補から始める 1 組のプロセスを使う。
各プロセスで 1 回予熱（`sample=0`）後に 3 回計測し、計 6 組を得た。
THP は mimalloc の透過的な巨大ページの設定。既定では `MIMALLOC_ALLOW_THP` を環境から外し、無効では `0` を渡した。

原稿は [コンパイル](../2026-12-27-manuscript-compile/compile.rs)の `compile_with_math_literals` だけを測った。
標準環境の準備、実行、フォント処理、HTML・PDF の生成は含まない。
[編集](../2026-12-27-rowan-comparison/edit.rs)は毎回新しいセッションを作り、1,024 関数の原文を検査してから
`f512` の直前に `our extra y = false` と改行を挿入した。再解析 59 バイト、既存 1,024 件を再利用、新規 1 件を解いた。
初回検査と編集の計測区間を分け、型、再利用統計、実行結果を計測範囲外で照合した。

### 最終版と旧版の比較

| THP | 処理 | 旧版 | 最終版 | 変化率 | 組の差 | 短縮 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 既定 | 花とグラフ | 165.172 (151.000–242.910) | 164.957 (160.157–495.745) | -0.13% | +0.159 | 3/6 |
| 既定 | 花とグラフ ユーザー CPU | 158.577 (150.984–163.904) | 161.447 (158.371–177.028) | +1.81% | +2.870 | 2/6 |
| 既定 | 花とグラフ システム CPU | 8.034 (0.000–79.842) | 4.074 (0.006–318.622) | -49.30% | -5.711 | 3/6 |
| 既定 | 格子路 | 190.926 (159.671–260.679) | 189.361 (173.273–242.563) | -0.82% | -16.922 | 4/6 |
| 既定 | 格子路 ユーザー CPU | 168.620 (159.618–184.170) | 174.764 (164.965–182.995) | +3.64% | +4.207 | 2/6 |
| 既定 | 格子路 システム CPU | 16.029 (0.000–55.846) | 10.309 (3.760–59.527) | -35.68% | -10.039 | 4/6 |
| 既定 | 編集 | 0.369 (0.300–0.444) | 0.372 (0.332–0.463) | +0.71% | -0.028 | 4/6 |
| 既定 | 編集前の初回検査 | 9.823 (9.095–10.210) | 9.958 (9.309–10.196) | +1.37% | +0.128 | 2/6 |
| 無効 | 花とグラフ | 169.624 (164.587–197.758) | 171.415 (160.543–186.723) | +1.06% | +4.224 | 2/6 |
| 無効 | 花とグラフ ユーザー CPU | 167.678 (160.521–189.811) | 167.746 (157.098–172.497) | +0.04% | -0.764 | 3/6 |
| 無効 | 花とグラフ システム CPU | 3.854 (0.000–7.837) | 2.134 (0.000–20.065) | -44.62% | +0.067 | 2/6 |
| 無効 | 格子路 | 210.263 (192.625–246.951) | 203.204 (180.413–226.835) | -3.36% | -12.550 | 4/6 |
| 無効 | 格子路 ユーザー CPU | 191.844 (188.330–244.464) | 188.271 (174.027–226.678) | -1.86% | -10.452 | 4/6 |
| 無効 | 格子路 システム CPU | 4.097 (0.000–28.201) | 2.042 (0.000–32.177) | -50.17% | -2.056 | 4/6 |
| 無効 | 編集 | 0.690 (0.505–1.093) | 0.619 (0.556–0.747) | -10.29% | -0.034 | 4/6 |
| 無効 | 編集前の初回検査 | 12.930 (10.881–18.338) | 11.940 (10.899–12.596) | -7.66% | -0.794 | 4/6 |

`Graph::reach` と `shape::resolve_scoped` の命令減は原稿間でほぼ同じだった。
一方、最終版でもコンパイル本体の命令数の 36–38% を占める `Driver::solve_with` は
旧版から 0.1% 未満しか変わらなかった。グラフの局所的な改善だけでは、ここにかかる時間は縮めにくい。

既定の花とグラフでは 1 回のシステム CPU 時間が 318.622 ms に達した。外れ値を含む全試行を載せた。
格子路は両設定で 6 組中 4 組が短かったが、既定では両原稿でユーザー CPU 時間の中央値が増えた。
編集と初回検査も設定で符号が入れ替わった。実時間の差を命令数の差だけからは説明できない。
最大 RSS が増えた原因は今回の計測では特定できていない。

### 調整版で見つかった悪化

最終版の前に、グラフと伝播だけを調整した版の時間も測定した。既定の格子路は最初の 6 組で +26.02%、
起動順を逆にした次の 6 組で −0.11%。計 12 組の中央値では +17.32%、システム CPU 時間が
11.764 ms から 27.572 ms に増えた。最大 RSS の中央値は 102,708 KiB から 107,036 KiB に増えた。
THP 無効でも最大 RSS は 97,512 KiB（97,480–97,516）から 101,824 KiB（101,816–101,924）に増えた。
この版ではアロケータへの累計要求量を減らしても、生存バイト数のピークは両原稿で変わらなかった。
この結果を受けて、最終版では内部の表の寿命と参照先の表現を見直した。

下表は調整版の 2 系列をまとめた値。最終版との直接比較には使えない。
JSON Lines の `comparison` は比較対象を表す。各比較内で `version=before` は旧版、
`version=after` はその候補を表す。

| THP | 処理 | 旧版 | 調整版 | 変化率 | 組の差 | 短縮 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 既定 | 花とグラフ | 179.561 (168.163–275.050) | 193.809 (172.493–260.067) | +7.94% | +11.111 | 5/12 |
| 既定 | 格子路 | 194.825 (170.707–247.633) | 228.566 (166.458–389.492) | +17.32% | +9.508 | 4/12 |
| 既定 | 編集 | 0.447 (0.393–0.594) | 0.468 (0.387–0.638) | +4.86% | +0.026 | 4/12 |
| 既定 | 編集前の初回検査 | 10.295 (9.513–11.889) | 10.136 (9.382–11.729) | -1.54% | -0.028 | 6/12 |
| 無効 | 花とグラフ | 191.140 (161.638–225.799) | 193.882 (160.996–222.092) | +1.43% | -1.233 | 6/12 |
| 無効 | 格子路 | 198.763 (171.880–233.920) | 196.818 (176.596–226.850) | -0.98% | -2.697 | 6/12 |
| 無効 | 編集 | 0.460 (0.332–0.673) | 0.500 (0.338–0.586) | +8.72% | +0.038 | 4/12 |
| 無効 | 編集前の初回検査 | 10.326 (9.157–12.581) | 10.580 (9.455–13.458) | +2.47% | +0.114 | 5/12 |

## 回帰検査

- 旧版と 3 候補を比較した。143 入力から得た構文木のイベント 344,542 件、診断 87 件、回復 64 件の記録
  （13,237,967 バイト）が一致した。位置のテスト 3 件も各版で成功した。
  型や診断位置を含む 8 ケース、連続した編集の受理と棄却各 192 件、
  編集後の実行結果、両原稿のコンパイル結果、HTML、PDF も照合した。`tools/census/yumark_graphics.py` で
  小数の座標、スコープ、ラベル、更新と回復を検査した。
- 公開用の最終版で下記の単体テスト 425 件、`script_rows` 1,094 件、その他の結合テスト 35 組 920 件に成功。
  合計 2,439 件成功、失敗 0 件、無視 15 件。3 頂点の全 512 グラフで各始点集合からの到達可能性を
  推移閉包と比べた。重複する辺、入口の付け替え、スカラーと名目型の衝突を報告する関数の順も検査した。
  参照先の明示的な表と省略した表について、有効な位置、末尾の外側、空の表、`usize::MAX` で型とエラーを比較した。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --offline --locked --workspace`、
  `cargo check --offline --locked -p yu-core --no-default-features` が成功した。
  ワークスペース全体のテストと Lean のビルドは実施していない。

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
  --test yumark_chapters --test typeset --test script_incremental --
```

## 再現手順

検証記録を含むコミットのルートで Bash、Rust 1.100.1、Python 3.14.4、GNU time、binutils、Valgrind 3.26.0、TeX Live を使う。
実測機は Core i7-12700、WSL2（Linux 6.18.58.1 x86_64）、release、mimalloc。
実測では版ごとに旧版のビルド先を複製し、`cargo clean --release -p yu-core` の後に再ビルドした。
以下では空のビルド先から作る。比較用ツールは全版を Rowan にリンクする。
実行後は各作業ツリーを `git worktree remove` で取り外せる。

```bash
set -eu -o pipefail
ulimit -s 65536
d=notes/verification/2026-12-27-inference-graph
n=notes/verification/2026-12-27-rowan-comparison
w=$(mktemp -d)
export YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
mkdir "$w/fonts"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
  ln -s "$(kpsewhich "$f")" "$w/fonts/$f"
done
sed '/then tree=yu_index_tree; fi/d' "$n/link.sh" > "$w/link.sh"
python3 -B "$d/trace.py" "$w"
for version in before middle tuned after; do
  git worktree add --detach "$w/$version" 2fbfa159d1
  if [[ $version != before ]]; then
    rev=8684409f8a
    if [[ $version == tuned ]]; then rev=2a87bc0cb3; fi
    if [[ $version == after ]]; then rev=a4c76e4da8; fi
    git diff --binary c37f85a5f6 "$rev" -- crates/yu-core/src | git -C "$w/$version" apply
  fi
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
  dir="$w/target-$version/release/build"
  dep=()
  for folder in "$dir"/*/*/out; do dep+=(-L "dependency=$folder"); done
  for name in yu_core mimalloc libc; do
    file=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
    dep+=(--extern "$name=$file")
  done
  rustc --edition 2024 -C opt-level=3 --cfg cursors --cfg sites -C relocation-model=static \
    -C link-arg=-no-pie "$w/sizes.rs" "${dep[@]}" -o "$w/sizer-$version"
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
    callgrind_annotate --inclusive=yes --auto=no --threshold=100 "$dest.cg" > "$dest.full"
    time timeout 45 taskset -c 12 "$w/sizer-$version" "$src" > "$dest.stacks"
    python3 -B "$d/trace.py" "$w" "$version" "$task" >> "$w/profile.jsonl"
  done
done
python3 -B tools/census/yumark_graphics.py "$w/target-after/release/examples/math_pdf"
time timeout 160 taskset -c 8 python3 -B - "$w" > "$w/memory.jsonl" <<'PY'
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
for mode in default off; do
  time timeout 160 taskset -c 8 python3 -B "$n/compare.py" "$w" "$mode" > "$w/$mode.jsonl"
done
```

上の `memory` と `compare.py` は最終版との比較。調整版との比較には別のディレクトリを用意し、
以下のように `after` を調整版に向けて、上の `memory` と `compare.py` の部分を再実行する。

```bash
mkdir "$w/pair"
for prefix in count edit-count compile edit; do
  ln -s "$w/$prefix-before" "$w/pair/$prefix-before"
  ln -s "$w/$prefix-tuned" "$w/pair/$prefix-after"
done
for task in graphics paths edit; do
  ln -s "$w/$task-before.report" "$w/pair/$task-before.report"
done
w="$w/pair"
```

調整版の既定の格子路で最初の 6 組の時間と最大 RSS が増えたため、同じ計測器で格子路の最大 RSS を THP 無効でも調べた。
時間測定は次のように起動順を反転して追加した。記録には測定回の `trial`、メモリには設定 `thp` と組番号 `sample` を加えた。

```bash
sed 's/for reverse in (False, True):/for reverse in (True, False):/' "$n/compare.py" > "$w/swapped.py"
time timeout 160 taskset -c 8 python3 -B - "$w" > "$w/paths-off-2.jsonl" <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import sys

sys.path.insert(0, 'notes/verification/2026-12-27-rowan-comparison')
from compare import memory

os.environ["MIMALLOC_ALLOW_THP"] = "0"
with TemporaryDirectory() as tmp:
    for reverse in (False, True, False):
        versions = ("after", "before") if reverse else ("before", "after")
        for task in ("paths",):
            for version in versions:
                memory(Path(sys.argv[1]), Path(tmp), task, version)
PY
for mode in off default; do
  time timeout 160 taskset -c 8 python3 -B "$w/swapped.py" "$w" "$mode" > "$w/$mode-2.jsonl"
done
```

CPU 8 の各測定器は起動前に論理 CPU 8 と 9 の負荷が各 15% 以下、全体が 5.2 コア未満である状態を 4 秒間待った。
専有機ではなく測定中に他のビルドも走った。
最初の 114 起動・122.869 秒で時間と最大 RSS の増加を観測した。表の寿命と参照先を変えた候補を
旧版と比較するために、利用者の承認済みの拡張範囲内で上限を 125 起動から 200 起動に広げた。
時間の上限は 600 秒のままとした。合計 181 起動・167.998 秒。
内訳は割り当ての追跡 8、Callgrind 8、Python 9、時間測定用 72、メモリ測定用 42 と GNU time 42。
ビルド、照合、負荷の低下待ち、集計は除外した。
