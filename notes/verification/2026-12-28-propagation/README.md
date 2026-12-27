# 演算子の型を決めるときにたどる依存関係

2026-12-28。YuMark の 2 原稿では、演算子の判定に必要な点は全体の 18〜19% だった。
必要な点を選んでから強連結成分に分けると、演算子の解決の命令数は 53.72%、52.97% 減った。
これを含む `Driver::solve_with` は 3.14%、3.18% 減、コンパイル本体は 1.20%、1.10% 減。
演算が密な多項式ではグラフ全体を直接使う分岐を設け、同じ演算子の解決で 5.75% 減った。

原稿全体のコンパイル時間には一貫した短縮を確認できなかった。既定設定の 12 組の中央値で
「花とグラフ」は 233.955 → 222.973 ms、「格子路」は 257.803 → 266.606 ms。
後者の既定設定では 2 系列とも中央値が増えた（+7.28%、+19.70%）。組ごとの差では 12 組中 7 組で遅く、
システム CPU 時間の差の中央値が +28.505 ms だった。巨大ページを無効にした場合も「格子路」は
合算で +5.86% だが、系列別の方向は分かれた（+7.30%、−2.27%）。実時間の悪化の可能性は残る。

既定設定の累計要求量は 2 原稿とも約 4 MB 減った。確保と再確保の合計回数は各 0.02% 増えた。
生存量のピークは変わらず、最大 RSS の中央値は順に −1.06%、+2.69% だった。
1,024 関数の途中への挿入では、再利用件数、確保と再確保の回数、累計要求量に差はなかった。

## 演算子の判定に必要な入力

[前回](../2026-12-28-expression-walks/)の計測で `Driver::solve_with` が両原稿とも約 4 億命令を占めた。
その中で[演算子と比較の解決](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/operators.rs)は、
演算に関係のない値も含め、グラフ全体を強連結成分に分けて下限を伝播していた。
[未使用の宣言を含む検査](../../design/2026-12-22-inference-cost.md)を保ち、この局所的な分割の入力を絞った。

[旧版での計数](inputs.py)は、除算の仮の依存辺を追加した直後に、すべての演算子の入力と出力および比較式の両辺を起点に、
値の供給元をたどった。各分割で同じ点は一度だけ数えた。[記録](inputs.jsonl)は入力ごとの延べ数。
全体分割は最終版の分岐条件を満たす回数。
この確認は別のデバッグビルドで行い、両原稿の PDF と多項式の実行結果を計測版と照合した。計時には含めていない。

| 原稿 | バイト | 分割回数 | 点の総数 | 必要な点 | 辺の総数 | 必要な辺 | 全体分割 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 花とグラフ | 3,240 | 376 | 51,766 | 9,497 | 18,965 | 8,723 | 0 |
| 格子路 | 3,890 | 372 | 52,705 | 9,805 | 19,477 | 9,031 | 0 |
| 多項式 | 9,111 | 33 | 2,438 | 2,371 | 3,107 | 3,074 | 32 |

- 初版では[供給元を集める処理](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/operators/inputs.rs)で
  到達した点を連番にし、[既存の分割](../../../crates/yu-core/src/recursive/graph.rs)に渡す。
  集めた点の供給元はすべて集合に入るので、各点からたどれる経路と循環が残る。
  分割後は点の番号を元に戻す。下限の結合とフラグの論理和は独立な成分の順に依存しない。
  診断や辞書の選択は従来どおり元の演算子列、比較式列の順に行う。
- 除算の仮の辺は分割後に外し、数値の辞書が選ばれたときだけ下限を出力に伝える。
  未解決の演算子をまとめる際に加える辺の両端も最初から含める。
  集合の外の未確定な入力にも上限の伝播を開始させる役割があるため、フラグをもう一つ用意して存在を記録する。
- 直接参照版では各点の供給元を元のグラフから直接読み、連番の辺の置き場に使用済みの空の領域を借りる。
  構造の下限があるときだけ、引数の位置を調べる処理が値の辺をたどり得る。この場合は従来と同じく
  供給元の列を一時的に退避し、判定前に元の順で戻す。作業領域は各判定で空に戻し、投機的な検査をまたいで結果を共有しない。
- 最終版では演算子と比較の個数の和を 2 倍した値が全体の点数以上なら、元のグラフを直接分割する。
  起点を列挙するだけで点の総数に達する場合に、連番を作る処理と辺の複製を省ける。

全体の点数を N、選んだ点数を V、選んだ辺数を E とする。元の番号から引く配列の初期化は O(N)、
供給元の探索と分割、下限の集約は O(V + E)。一時領域は O(N + V + E)。
全体を直接分割する場合は全辺の数を M として O(N + M)。
構造の下限があるときの退避と復元は O(N)。上限の伝播は引き続きグラフ全体を扱う。

## 演算の多い例での確認

整数引数の 24 次多項式をホーナー法で書いた関数を 32 個宣言し、最初の関数を 1 に適用した。
係数は再現手順のとおり。旧版、直接参照版、最終版で 32 個の型と出力 `301` を含む報告が一致した。
この例ではほぼ全点（97.25%）に到達する。常に点を絞ると演算子の解決が 17.17% 増えたため、
全体を直接渡す分岐を加えた。最終版では同じ処理を旧版比 5.75% 削減できた。
起点の重複と長い依存経路があるので、起点の個数から実際の到達率を厳密には予測できない。

[多項式の記録](poly.jsonl)は[確保の計数用プログラム](../2026-12-27-inference-storage/count.rs)での値。
この例のプロセス全体の値には標準環境の準備と計数処理が含まれる。

| 多項式 | 旧版 | 直接参照 | 最終版 |
| --- | ---: | ---: | ---: |
| `Graph::resolve_operators` (Ir) | 1,517,306 | 1,777,774 | 1,430,026 |
| `Driver::solve_with` (Ir) | 13,552,578 | 13,812,619 | 13,465,083 |
| `Prelude::compile_body` (Ir) | 26,259,661 | 26,519,633 | 26,171,981 |
| プロセス全体 (Ir) | 52,453,065 | 52,713,178 | 52,365,770 |
| 累計要求量 (B) | 4,725,466 | 4,819,303 | 4,666,919 |

## 実原稿の命令数

[原稿の記録](profile.jsonl)は `math_pdf --timings --flow` を使った。
多項式と実原稿は各版、各入力とも CPU 12 に固定し、予熱なしで Callgrind を 1 回ずつ実行した。
Ir は呼び出し先を含む命令数で、入れ子の処理は重複する。実時間は別に測定した。

| 原稿 | 対象 | 旧版 | 初版 | 直接参照 | 最終版 | 旧版比 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 花とグラフ | `Graph::resolve_operators` | 23,590,949 | 12,785,285 | 10,956,549 | 10,916,913 | -53.72% |
| 花とグラフ | `Graph::finish_values` | 58,544,334 | 47,700,824 | 45,913,645 | 45,867,612 | -21.65% |
| 花とグラフ | `Graph::align_products` | 100,646,109 | 100,502,020 | 100,582,827 | 100,565,497 | -0.08% |
| 花とグラフ | `Graph::solve` | 192,106,630 | 181,137,055 | 179,459,901 | 179,364,413 | -6.63% |
| 花とグラフ | `Driver::solve_with` | 405,431,531 | 394,372,993 | 392,853,288 | 392,693,725 | -3.14% |
| 花とグラフ | `Prelude::compile_body` | 1,069,881,041 | 1,058,628,802 | 1,057,414,143 | 1,057,006,858 | -1.20% |
| 花とグラフ | PDF 作成全体 | 1,370,186,696 | 1,358,799,735 | 1,357,517,044 | 1,357,141,021 | -0.95% |
| 格子路 | `Graph::resolve_operators` | 24,224,515 | 13,334,100 | 11,436,220 | 11,391,592 | -52.97% |
| 格子路 | `Graph::finish_values` | 61,482,801 | 50,601,942 | 48,668,135 | 48,659,065 | -20.86% |
| 格子路 | `Graph::align_products` | 104,813,236 | 104,800,097 | 104,762,974 | 104,765,874 | -0.05% |
| 格子路 | `Graph::solve` | 200,365,553 | 189,482,187 | 187,541,147 | 187,514,827 | -6.41% |
| 格子路 | `Driver::solve_with` | 407,758,629 | 396,688,814 | 394,725,878 | 394,800,620 | -3.18% |
| 格子路 | `Prelude::compile_body` | 1,176,965,825 | 1,165,109,263 | 1,163,714,484 | 1,164,003,802 | -1.10% |
| 格子路 | PDF 作成全体 | 1,695,354,259 | 1,683,552,987 | 1,682,112,105 | 1,682,357,198 | -0.77% |

## コンパイル中のメモリ

[各プロセスの記録](memory.jsonl)から、THP の設定ごとに 3 組の中央値と最小–最大を示す。一致した値は 1 個だけ記した。
原稿は標準環境の準備後からコンパイル結果を返すまで、編集は初回検査の後から編集結果を返すまでを計数した。
Rust のグローバルアロケータで確保と再確保を数え、累計要求量には再確保後のサイズを加えた。
ピークと終了時の増分は開始時の生存バイト数を引いた。最大 RSS は GNU time が記録したプロセス全体の値で、
計数範囲外の処理やアロケータが保持するページも含む。

### 既定設定

| 対象 | 計測値 | 旧版 | 新版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | 確保と再確保の回数 | 1,225,168 (1,225,059–1,225,208) | 1,225,442 (1,225,251–1,225,482) | +0.02% |
| 花とグラフ | 累計要求量 (B) | 207,196,984 (207,196,107–207,203,247) | 203,229,334 (203,225,157–203,231,220) | -1.91% |
| 花とグラフ | ピークの増分 (B) | 47,389,697 | 47,389,697 | +0.00% |
| 花とグラフ | 終了時の増分 (B) | 27,570,216 | 27,570,216 | +0.00% |
| 花とグラフ | 最大 RSS (KiB) | 93,544 (84,180–93,660) | 92,552 (90,696–92,612) | -1.06% |
| 格子路 | 確保と再確保の回数 | 1,351,743 (1,351,598–1,351,833) | 1,351,966 (1,351,883–1,352,094) | +0.02% |
| 格子路 | 累計要求量 (B) | 244,163,263 (244,160,876–244,174,730) | 240,118,609 (240,116,419–240,120,343) | -1.66% |
| 格子路 | ピークの増分 (B) | 60,515,454 | 60,515,454 | +0.00% |
| 格子路 | 終了時の増分 (B) | 36,369,439 | 36,369,439 | +0.00% |
| 格子路 | 最大 RSS (KiB) | 102,840 (102,476–102,892) | 105,608 (97,576–105,988) | +2.69% |
| 編集 | 確保と再確保の回数 | 2,740 | 2,740 | +0.00% |
| 編集 | 累計要求量 (B) | 699,087 | 699,087 | +0.00% |
| 編集 | ピークの増分 (B) | 377,108 | 377,108 | +0.00% |
| 編集 | 終了時の増分 (B) | 161,479 | 161,479 | +0.00% |
| 編集 | 最大 RSS (KiB) | 35,640 (32,176–35,672) | 35,616 (32,024–35,788) | -0.07% |

### mimalloc の巨大ページ利用を無効にした補足測定

| 対象 | 計測値 | 旧版 | 新版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | 確保と再確保の回数 | 1,225,310 (1,225,294–1,225,370) | 1,225,566 (1,225,380–1,225,574) | +0.02% |
| 花とグラフ | 累計要求量 (B) | 207,204,655 (207,198,227–207,208,328) | 203,229,504 (203,220,392–203,234,184) | -1.92% |
| 花とグラフ | ピークの増分 (B) | 47,389,697 | 47,389,697 | +0.00% |
| 花とグラフ | 終了時の増分 (B) | 27,570,216 | 27,570,216 | +0.00% |
| 花とグラフ | 最大 RSS (KiB) | 80,452 (80,444–80,588) | 82,604 (82,580–82,832) | +2.67% |
| 格子路 | 確保と再確保の回数 | 1,351,813 (1,351,551–1,351,834) | 1,351,909 (1,351,817–1,352,076) | +0.01% |
| 格子路 | 累計要求量 (B) | 244,165,183 (244,163,703–244,170,266) | 240,118,632 (240,117,767–240,123,492) | -1.66% |
| 格子路 | ピークの増分 (B) | 60,515,454 | 60,515,454 | +0.00% |
| 格子路 | 終了時の増分 (B) | 36,369,439 | 36,369,439 | +0.00% |
| 格子路 | 最大 RSS (KiB) | 97,252 (97,144–97,376) | 99,280 (96,724–99,400) | +2.09% |
| 編集 | 確保と再確保の回数 | 2,740 | 2,740 | +0.00% |
| 編集 | 累計要求量 (B) | 699,087 | 699,087 | +0.00% |
| 編集 | ピークの増分 (B) | 377,108 | 377,108 | +0.00% |
| 編集 | 終了時の増分 (B) | 161,479 | 161,479 | +0.00% |
| 編集 | 最大 RSS (KiB) | 22,472 (22,388–22,744) | 22,672 (22,608–22,712) | +0.89% |

## 実時間

[時間の全記録](times.jsonl)の単位は ns。表は ms で、各版の中央値（最小–最大）、丸め前の中央値どうしの変化率、
同じ組の差（新版 − 旧版）の中央値、新版が短かった組数を示す。組ごとに先に動かす版を入れ替えた。
1 系列は旧版から始める 1 組のプロセスと、新版から始める 1 組のプロセスを使う。
各プロセスで 1 回予熱（`sample=0`）後に 3 回計測し、系列ごとに 6 組を得た。
初回の既定設定で両原稿が 5% 以上遅く、システム CPU 時間の変動も大きかったため、同じ手順で 1 系列を追加した。
以下の表は 2 系列を合わせた 12 組の集計。
THP は mimalloc の透過的な巨大ページの設定。既定では `MIMALLOC_ALLOW_THP` を環境から外し、無効では `0` を渡した。

原稿は [コンパイル](../2026-12-27-manuscript-compile/compile.rs)の `compile_with_math_literals` だけを測った。
標準環境の準備、実行、フォント処理、HTML・PDF の生成は含まない。
[編集](../2026-12-27-rowan-comparison/edit.rs)は毎回新しいセッションを作り、1,024 関数の原文を検査してから
`f512` の直前に `our extra y = false` と改行を挿入した。再解析 59 バイト、既存 1,024 件を再利用、新規 1 件を解いた。
初回検査と編集の計測区間を分け、型、再利用統計、実行結果を計測範囲外で照合した。

| THP | 処理 | 旧版 | 新版 | 変化率 | 組の差 | 短縮 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 既定 | 花とグラフ | 233.955 (180.861–449.213) | 222.973 (166.268–349.748) | -4.69% | -9.477 | 7/12 |
| 既定 | 花とグラフ ユーザー CPU | 181.352 (165.738–227.953) | 181.302 (155.528–221.252) | -0.03% | -9.338 | 9/12 |
| 既定 | 花とグラフ システム CPU | 30.885 (0.462–268.292) | 38.106 (0.000–152.571) | +23.38% | +4.382 | 5/12 |
| 既定 | 格子路 | 257.803 (179.629–437.509) | 266.606 (183.987–458.457) | +3.41% | +44.497 | 5/12 |
| 既定 | 格子路 ユーザー CPU | 221.903 (172.456–272.656) | 210.463 (179.149–301.326) | -5.16% | +5.262 | 5/12 |
| 既定 | 格子路 システム CPU | 28.420 (0.000–187.896) | 72.168 (0.000–203.127) | +153.93% | +28.505 | 5/12 |
| 既定 | 編集 | 0.567 (0.457–0.730) | 0.534 (0.475–0.936) | -5.96% | +0.018 | 5/12 |
| 既定 | 編集前の初回検査 | 11.264 (10.065–12.775) | 10.547 (9.833–14.039) | -6.36% | -0.574 | 8/12 |
| 無効 | 花とグラフ | 171.965 (153.911–189.427) | 168.459 (153.470–240.455) | -2.04% | +4.186 | 5/12 |
| 無効 | 花とグラフ ユーザー CPU | 162.168 (150.062–181.116) | 164.894 (151.952–220.827) | +1.68% | +3.923 | 4/12 |
| 無効 | 花とグラフ システム CPU | 9.881 (0.000–20.176) | 5.934 (0.000–23.825) | -39.95% | -3.988 | 7/12 |
| 無効 | 格子路 | 176.845 (163.795–235.712) | 187.214 (162.176–209.332) | +5.86% | +4.143 | 6/12 |
| 無効 | 格子路 ユーザー CPU | 172.012 (157.168–203.599) | 172.519 (162.177–200.384) | +0.29% | -1.290 | 7/12 |
| 無効 | 格子路 システム CPU | 6.008 (0.000–32.053) | 6.250 (0.000–27.823) | +4.04% | -3.885 | 7/12 |
| 無効 | 編集 | 0.404 (0.341–0.614) | 0.384 (0.334–0.512) | -5.01% | -0.019 | 7/12 |
| 無効 | 編集前の初回検査 | 9.935 (8.981–10.224) | 9.722 (9.005–11.198) | -2.14% | -0.286 | 7/12 |

## 比較条件

基準は `5248497d09`。初版は `c95bb9c505..1d7cb6b546`、直接参照版は `c95bb9c505..e735b21009`、最終版は `c95bb9c505..f8bd1a517f` の
`crates/yu-core/src` の差分を同じ基準に載せて比較した。ビルド開始後に追加したテストは release 版に含まれない。
公開時は並行作業のリスト型推論の修正を含む `c95bb9c505` に載せ直し、コードの差分の一致を検査した。
公開用の版で下記の回帰検査を行った。並行作業の変更後の実時間は未計測。
実時間とメモリは CPU 8 に固定した。
開始前に CPU 8 と 9 の負荷が 4 秒連続で各 15% 以下であり、全体の負荷が 5.2 コアを下回ることを確認した。

命令計測、時間計測、確保計数を分け、原稿と編集の結果を版ごとに別プロセスで比較するため、了承済みの拡張枠内で
155 起動、計時 600 秒を上限とした。実績は 137 起動（Callgrind 11、Python 6、時間計測の子 48、メモリ計測の子 36 と GNU time 36）、計時合計 166.069 秒。
ビルド、正しさの検査、負荷待ち、集計は含めない。計測データには時間の系列番号 `trial=1,2`、メモリの組番号 `sample=1..3` と
THP の設定（`default` または `off`）を付けた。

## 回帰検査

計測用の 4 版で、143 入力の構文木イベント 350,412 件、診断 87 件、回復 64 件を含む出力がバイト単位で一致し、
位置のテスト 3 件も成功した。型や診断範囲を含む 8 ケース、連続編集の受理と棄却各 192 件、
編集後の実行結果、両原稿のコンパイル結果、HTML、PDF が一致した。
`tools/census/yumark_graphics.py` で小数の座標、スコープ、ラベル、更新と回復を検査した。

公開用の作業ツリーで、下記の単体テスト 461 件、`script_rows` 1,111 件、
その他の結合テスト 39 組 1,077 件に成功した。合計 2,649 件成功、失敗 0 件、無視 15 件。
書式、依存関係、ワークスペースおよび既定機能を外した `yu-core` のチェックに成功した。
公開用のワークスペースの検査では `typeset/tex_symbols.rs` の `letter`、計測用の `math_pdf` のビルドでは
`scene/array.rs` と `scene/graphic.rs` に未使用の警告が出た。いずれも変更対象外。
ワークスペース全体のテストと Lean のビルドは実施していない。

- [演算子の照合](expressions.rs)では演算・比較・条件式 12 種、関数の形 4 種、引数 4 種を組み合わせた。
  4 版で受理した 114 例の型と実行結果、棄却した 78 例の診断と範囲が一致した。
  [前回の局所的な注釈 192 例](../2026-12-28-expression-walks/signatures.rs)の結果も一致した。
- 3 点の有向グラフ 512 通りと起点の部分集合 8 通りを組み合わせ、4,096 ケースで
  供給元の範囲、全体の分割と共通する成分の構成、処理順の制約を照合した。
  範囲外の引数による上限の伝播、構造の下限を直接持つ場合と別の値を経由する場合の区別も調べた。
  除算の結果が有理数として比較に渡ることを、分割の両経路で確認した。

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

## 再現手順

検証記録を含むコミットのルートで Bash、Rust 1.100.1、Python 3.14.4、GNU time、binutils、Valgrind 3.26.0、TeX Live を使う。
実測機は Core i7-12700、WSL2（Linux 6.18.58.1 x86_64）、release、mimalloc。
実測では変更後の版を作るときに旧版のビルド先を複製し、`cargo clean --release -p yu-core` の後に再ビルドした。
以下では空のビルド先から作る。比較用ツールは 4 版を Rowan にリンクする。
実行後は作業用の差分だけを外し、各作業ツリーを `git worktree remove` で取り外せる。

```bash
set -eu -o pipefail
ulimit -s 65536
d=$(realpath notes/verification/2026-12-28-propagation)
n=notes/verification/2026-12-27-rowan-comparison
w=$(mktemp -d)
export YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
mkdir "$w/fonts"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
  ln -s "$(kpsewhich "$f")" "$w/fonts/$f"
done
sed '/then tree=yu_index_tree; fi/d' "$n/link.sh" > "$w/link.sh"
git worktree add --detach "$w/before" 5248497d09
git worktree add --detach "$w/first" 5248497d09
git worktree add --detach "$w/sparse" 5248497d09
git worktree add --detach "$w/after" 5248497d09
git diff --binary c95bb9c505 1d7cb6b546 -- crates/yu-core/src | git -C "$w/first" apply
git diff --binary c95bb9c505 e735b21009 -- crates/yu-core/src | git -C "$w/sparse" apply
git diff --binary c95bb9c505 f8bd1a517f -- crates/yu-core/src | git -C "$w/after" apply
cd "$w/before"
for version in before first sparse after; do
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
  rustc --edition 2024 -C opt-level=3 "$d/expressions.rs" "${dep[@]}" \
    --extern "yu_core=$(find "$dir" -name 'libyu_core-*.rlib' -print -quit)" -o "$w/expressions-$version"
  "$w/expressions-$version" > "$w/$version.expressions"
  cmp "$w/before.expressions" "$w/$version.expressions"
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
mkdir -p "$w/dense"
python3 -B - > "$w/dense/poly.yu" <<'POLY'
for i in range(32):
    term = "1"
    for j in range(24):
        term = f"({term} * x + {i + j + 1})"
    print(f"our poly{i}(x:int) = {term}")
print("say (poly0 1)")
POLY
for version in before sparse after;do
  echo "$version" | "$w/compile-$version" "$w/dense/poly.yu" "$w/dense/$version.report" > /dev/null
  cmp "$w/dense/before.report" "$w/dense/$version.report"
done
for version in before sparse after; do
  target="$w/dense/$version"
  { time timeout 90 taskset -c 12 valgrind --tool=callgrind --callgrind-out-file="$target.cg" \
      "$w/count-$version" "$w/dense/poly.yu" > "$target.memory"; } 2> "$target.log"
  callgrind_annotate --inclusive=yes --auto=no --threshold=100 "$target.cg" > "$target.cg-text"
done
python3 -B - "$w/dense" > "$w/poly.jsonl" <<'DENSE'
from pathlib import Path
import json, sys
for version in ("before", "sparse", "after"):
    folder = Path(sys.argv[1])
    lines = (folder / f"{version}.cg-text").read_text().splitlines()
    row = dict(version=version)
    for key in ("Graph>::resolve_operators", "Driver>::solve_with", "Prelude>::compile_body", "PROGRAM TOTALS"):
        marker = ("script::rows::graph::" if key.startswith("Graph") else "") + key
        line, = (s for s in lines if marker + " " in s or s.endswith(marker))
        row[key] = int(line.split()[0].replace(",", ""))
    keys, values = (folder / f"{version}.memory").read_text().splitlines()
    row.update(zip(keys.split(), map(int, values.split()), strict=True))
    print(json.dumps(row))
DENSE
git worktree add --detach "$w/trace" 5248497d09
python3 -B "$d/inputs.py" --instrument "$w/trace"
(cd "$w/trace" && CARGO_TARGET_DIR="$w/dev" CARGO_PROFILE_DEV_DEBUG=0 cargo build -j 3 \
  --locked -p yu-core --features syntax,pdf --example math_pdf)
for task in graphics paths; do
  (cd "$w/trace" && "$w/dev/debug/examples/math_pdf" --flow "examples/yumark_$task/main.yu" \
    "$w/probe-$task.pdf" 2> "$w/probe-$task.txt")
  cmp "$w/probe-$task.pdf" "$w/$task-before.pdf"
done
dir="$w/dev/debug/build"
dep=()
for folder in "$dir"/*/*/out; do dep+=(-L "dependency=$folder"); done
for name in yu_core mimalloc; do
  file=$(find "$dir" -name "lib$name-*.rlib" -print -quit)
  dep+=(--extern "$name=$file")
done
rustc --edition 2024 notes/verification/2026-12-27-manuscript-compile/compile.rs "${dep[@]}" \
  -o "$w/trace-poly"
echo debug | "$w/trace-poly" "$w/dense/poly.yu" "$w/dense/debug.report" \
  > /dev/null 2> "$w/dense/probe-poly.txt"
cmp "$w/dense/before.report" "$w/dense/debug.report"
python3 -B "$d/inputs.py" "$w/"probe-*.txt "$w/dense/probe-poly.txt" > "$w/inputs.jsonl"
git -C "$w/trace" restore -- crates/yu-core/src/effect/nominal/syntax/script/rows/graph/operators.rs
git worktree remove "$w/trace"
python3 -B - "$w" > "$w/profile.jsonl" <<'PROFILE'
from pathlib import Path
import json, sys
for task in ("graphics", "paths"):
    for version in ("before", "first", "sparse", "after"):
        row = dict(task=task, version=version)
        lines = (Path(sys.argv[1]) / f"{task}-{version}.cg-text").read_text().splitlines()
        for name in ("Graph>::resolve_operators", "Graph>::finish_values", "Graph>::align_products",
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
for mode in default off; do
  wait_for_cpu
  time timeout 160 taskset -c 8 python3 -B "$n/compare.py" "$w" "$mode" > "$w/$mode.jsonl"
done
sed 's/os.environ.pop("MIMALLOC_ALLOW_THP", None)/os.environ["MIMALLOC_ALLOW_THP"] = "0"/' \
  "$w/memory.py" > "$w/off-memory.py"
wait_for_cpu
time timeout 160 taskset -c 8 python3 -B "$w/off-memory.py" "$w" > "$w/off-memory.jsonl"
for mode in default off; do
  wait_for_cpu
  time timeout 160 taskset -c 8 python3 -B "$n/compare.py" "$w" "$mode" > "$w/repeat-$mode.jsonl"
done
python3 -B - "$w" <<'RESULTS'
import json, sys
from pathlib import Path
w = Path(sys.argv[1])
def rows(name):
    return list(map(json.loads, (w / (name + ".jsonl")).read_text().splitlines()))
def save(name, items):
    (w / (name + ".jsonl")).write_text("".join(json.dumps(r) + "\n" for r in items))
data = [dict(r, trial=i) for i, prefix in enumerate(("", "repeat-"), 1)
        for mode in ("default", "off") for r in rows(prefix + mode)]
save("times", data)
save("memory", [dict(r, sample=i//6 + 1, thp=mode)
                for name, mode in (("memory", "default"), ("off-memory", "off"))
                for i, r in enumerate(rows(name))])
RESULTS
cd - > /dev/null
git diff --binary c95bb9c505 e735b21009 -- crates/yu-core/src | git -C "$w/sparse" apply -R
git diff --binary c95bb9c505 f8bd1a517f -- crates/yu-core/src | git -C "$w/after" apply -R
git diff --binary c95bb9c505 1d7cb6b546 -- crates/yu-core/src | git -C "$w/first" apply -R
git worktree remove "$w/first"
git worktree remove "$w/sparse"
git worktree remove "$w/after"
git worktree remove "$w/before"
```
