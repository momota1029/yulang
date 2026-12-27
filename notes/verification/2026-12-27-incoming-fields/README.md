# 行型の照合で 2 本の入力と共通項目を直接処理する

2 つの YuMark 原稿を使い、型推論の `Graph::align_products` が入力の合流と項目の一致を調べる費用を測った。
この関数での集合への挿入呼び出しを約 75%、項目名の検索呼び出しを約 91% 削減した。
呼び出し先を含む同関数の実行命令数は花とグラフで 3.24%、格子路で 3.16% 減った。
`Prelude::compile_body` の命令数の減少は各 0.17%、0.25% にとどまる。

- コンパイル時間の中央値は既定設定で花とグラフが 9.62% 短縮し、格子路が 4.20% 延びた。
  新版のシステム CPU 時間が 169 ms と 186 ms に達する組もあった。
  巨大ページの利用を無効にすると花とグラフは 1.49%、格子路は 1.05% 延びた。
  後者の設定で格子路のユーザー CPU 時間は 6 組とも増えた。原稿全体での高速化は確認できず、実時間の悪化も否定できない。
- 1,024 関数の編集時間の中央値は既定で 0.444 ms から 0.412 ms、巨大ページ無効で 0.435 ms から 0.406 ms に短縮した。
  変更が直接効くのは新たに解く部分で、編集時間の差をこの照合処理だけで説明できない。
- 原稿の累計メモリ要求量は約 0.11–0.12% 増えた。生存バイト数のピークと終了時の増分は変わらなかった。
  最大 RSS の変化は既定で +1.86% と −7.84%、巨大ページ無効で −1.12% と −1.30% だった。

## 合流の重複検査

[前回の検証](../2026-12-27-product-frontier/)に続き、[行の照合](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph.rs)
の中で毎回作る表を調べた。構文木は全版とも Rowan であり、[未使用の宣言を含む検査](../../design/2026-12-22-inference-cost.md)
も共通である。値の流れには方向があるため、同じ二点の間でも逆向きの辺は別に扱う。
推論をまたいで表を保存しない。

[`Incoming`](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/incoming.rs) は最初に現れた辺だけを処理に渡す。旧版は各宛先の最初の入力元だけを直接記録し、
それ以外は入力元と宛先の組をハッシュ集合に登録していた。

- 新版でも宛先ごとの領域は 1 ワード。異なる 2 本目が来たら 2 つの入力元と宛先を配列に追記し、
  宛先の欄には最上位ビットを立てた配列の添字を置く。ポートも追記する要素も 1 ワード以上を占めるため、
  ベクトルに実際に入る添字は最上位ビットを使わない。未使用の印は全ビット 1 とした。
- 異なる 3 本目以降だけを集合で調べ、新規なら同じ配列に記録する。幅の広い合流で過去の辺を線形探索しない。
- 矛盾を報告する経路では旧版の集合の列挙順も再現する。重複する入力でも満杯の集合の拡張を引き起こし得る。
  そこで最初の入力元以外で初めて重複を検出したら、これまでの追記を順に旧版の集合へ入れ、
  重複した組から先は旧版と同じ操作を続ける。重複がなければ診断で必要になるまでこの再構成を行わない。
- ポート数を P、異なる辺の数を E、追加を試みた回数を A とすると、表の初期化を含む時間は期待 O(P + A)、
  領域は O(P + E)。再構成は照合あたり高々 1 回で O(E) の期待時間がかかる。
  入力元が多い場合には追記した配列と 3 本目以降の集合が共存する。

項目照合版で、入力元が一つのときの挿入と、合流時だけ必要な処理を別の関数に分けた。
最終版では前者を呼び出し元にインライン展開し、後者を関数として残すよう属性を指定した。

## 項目表

[レコードとタプルの照合](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/width.rs)では、
形だけが分かっている端点に、その端点専用の子ポートを割り当てる。
従来は項目名と新しい番号を集めて順序付きマップを作っていた。新版は既存の B 木を複製し、
キー順に元の子番号を対応表へ積みながら、値だけを新しい番号で置き換える。
元のキー列の再収集を省く。キーそのもののコピーと各端点の表は残る。
項目数と項目名の総バイト数に比例する費用がかかる。展開上限を調べる位置と既存の項目の扱いは変えない。

項目の照合では、両端の順序付きマップを同時に読む。同じ位置のキーが等しい場合だけその値を使い、
位置がずれた場合と片側の走査が先に終わった場合には、従来のキー検索で対応を決める。
使い手側の項目を順に処理し、書き込みや `any` の判定と、欠落した項目を記録する順番を保つ。

送り手と使い手の項目数を S、T とする。名前の比較を 1 回と数えると、同じ位置のキーを調べるのに最大 T 回、
位置で対応が取れなかった K 項目の検索に O(K log(S + 1)) を使う。
両側のキーが揃うと検索は不要だが、多くの項目がずれていると従来の検索に位置の比較が加わる。

## 実行命令数と呼び出し

花とグラフ（`examples/yumark_graphics/main.yu`、3,240 バイト）と
格子路（`examples/yumark_paths/main.yu`、3,890 バイト）をそれぞれ 1 回ずつ CPU 12 で PDF にした。Callgrind の Ir を
[関数ごとに記録](profile.jsonl)し、呼び出し先を含めて比較した。各段は包含関係にあり、合算できない。
最初の変更で合流の判定と項目表の展開を変え、次に項目の照合と挿入処理の分割、最後にインライン化の指定を加えた。
ビルドによる命令配置や別の関数の変化を含むため、版間の差のすべてを特定の箇所に帰することはできない。

[集計コード](calls.py)は Callgrind の `fn`、`cfn` と `calls` を読み、
照合、`Incoming` または `Width::align` から直接呼んだ回数を[呼び出し元別](calls.jsonl)に集計する。
集合への挿入は `(usize, usize)` をキーとする同じ型の集合への呼び出しを含み、再構成時の挿入も数える。
項目の名前検索は `Field` からポートを引く B 木の `search_tree`。インライン化された呼び出しは表に現れない。

| 原稿 | 呼び出し | 旧版 | 初版 | 項目照合 | 最終版 |
| --- | --- | ---: | ---: | ---: | ---: |
| 花とグラフ | 集合への挿入 | 16,374 | 4,043 | 4,043 | 4,043 |
| 花とグラフ | 名前検索 | 10,688 | 10,688 | 941 | 941 |
| 格子路 | 集合への挿入 | 17,623 | 4,480 | 4,480 | 4,480 |
| 格子路 | 名前検索 | 10,827 | 10,827 | 1,000 | 1,000 |

項目照合版では `Incoming::insert` の呼び出しが 77,028 回と 80,731 回あった。
最終版は挿入の先頭部分をループ内に展開し、`Incoming::join` の呼び出しが 16,249 回と 17,498 回になった。
再構成関数の呼び出しは 4 回と 8 回だった。

別に数えた[形の統合](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/shape.rs)の
`Classes::merge` からの名前検索（`merge_search_tree`）は全版で 11,266 回と 11,577 回だった。
こちらは不足するキーを統合先に追加する処理も含む。読み取り中の表が変化し得るため、
照合と同様に順に読める条件を別途調べる必要がある。

| 原稿 | 対象 | 旧版 | 初版 | 項目照合 | 最終版 | 旧版比 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 花とグラフ | `Graph::align_products` | 95,447,416 | 94,822,791 | 93,594,075 | 92,350,893 | -3.24% |
| 花とグラフ | `Graph::solve` | 182,562,054 | 181,843,346 | 180,596,250 | 179,371,090 | -1.75% |
| 花とグラフ | `Driver::solve_with` | 396,943,875 | 396,427,262 | 394,868,145 | 393,702,504 | -0.82% |
| 花とグラフ | `Prelude::compile_body` | 1,086,272,206 | 1,085,350,616 | 1,085,227,024 | 1,084,479,019 | -0.17% |
| 花とグラフ | PDF 作成全体 | 1,384,746,693 | 1,382,417,248 | 1,382,335,200 | 1,381,396,367 | -0.24% |
| 格子路 | `Graph::align_products` | 99,604,891 | 98,960,658 | 97,754,079 | 96,459,717 | -3.16% |
| 格子路 | `Graph::solve` | 190,891,860 | 190,136,715 | 188,978,374 | 187,650,978 | -1.70% |
| 格子路 | `Driver::solve_with` | 398,239,425 | 397,590,953 | 396,191,245 | 394,888,200 | -0.84% |
| 格子路 | `Prelude::compile_body` | 1,192,511,969 | 1,190,879,659 | 1,190,939,975 | 1,189,565,306 | -0.25% |
| 格子路 | PDF 作成全体 | 1,701,790,808 | 1,693,981,695 | 1,694,124,842 | 1,692,743,658 | -0.53% |

## コンパイル中のメモリ

[各プロセスの記録](memory.jsonl)から、THP の設定ごとに 3 組の中央値と最小–最大を示す。一致した値は 1 個だけ記した。
原稿は標準環境の準備後からコンパイル結果を返すまで、編集は初回検査の後から編集結果を返すまでを計数した。
Rust のグローバルアロケータで確保と再確保を数え、累計要求量には再確保後のサイズを加えた。
ピークと終了時の増分は開始時の生存バイト数を引いた。最大 RSS は GNU time が記録したプロセス全体の値で、
計数範囲外の処理やアロケータが保持するページも含む。

### 既定設定

| 対象 | 計測値 | 旧版 | 新版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | 確保と再確保の回数 | 1,213,343 (1,213,223–1,213,354) | 1,213,329 (1,213,322–1,213,361) | -0.00% |
| 花とグラフ | 累計要求量 (B) | 202,526,109 (202,523,683–202,529,350) | 202,773,739 (202,764,645–202,775,176) | +0.12% |
| 花とグラフ | ピークの増分 (B) | 46,993,385 | 46,993,385 | +0.00% |
| 花とグラフ | 終了時の増分 (B) | 27,353,416 | 27,353,416 | +0.00% |
| 花とグラフ | 最大 RSS (KiB) | 102,344 (102,032–102,376) | 104,244 (100,824–104,604) | +1.86% |
| 格子路 | 確保と再確保の回数 | 1,337,517 (1,337,467–1,337,597) | 1,337,506 (1,337,454–1,337,559) | -0.00% |
| 格子路 | 累計要求量 (B) | 239,257,620 (239,252,543–239,269,051) | 239,525,552 (239,522,849–239,525,960) | +0.11% |
| 格子路 | ピークの増分 (B) | 60,164,405 | 60,164,405 | +0.00% |
| 格子路 | 終了時の増分 (B) | 36,140,575 | 36,140,575 | +0.00% |
| 格子路 | 最大 RSS (KiB) | 128,744 (115,868–128,984) | 118,656 (108,644–118,940) | -7.84% |
| 編集 | 確保と再確保の回数 | 2,739 | 2,739 | +0.00% |
| 編集 | 累計要求量 (B) | 699,071 | 699,071 | +0.00% |
| 編集 | ピークの増分 (B) | 377,108 | 377,108 | +0.00% |
| 編集 | 終了時の増分 (B) | 161,479 | 161,479 | +0.00% |
| 編集 | 最大 RSS (KiB) | 35,880 (35,780–35,884) | 35,856 (35,688–35,948) | -0.07% |

### mimalloc の巨大ページ利用を無効にした補足測定

| 対象 | 計測値 | 旧版 | 新版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | 確保と再確保の回数 | 1,213,209 (1,213,142–1,213,496) | 1,213,263 (1,213,220–1,213,347) | +0.00% |
| 花とグラフ | 累計要求量 (B) | 202,522,950 (202,519,236–202,525,114) | 202,764,281 (202,763,757–202,767,557) | +0.12% |
| 花とグラフ | ピークの増分 (B) | 46,993,385 | 46,993,385 | +0.00% |
| 花とグラフ | 終了時の増分 (B) | 27,353,416 | 27,353,416 | +0.00% |
| 花とグラフ | 最大 RSS (KiB) | 81,076 (80,788–81,588) | 80,172 (80,168–80,328) | -1.12% |
| 格子路 | 確保と再確保の回数 | 1,337,480 (1,337,423–1,337,529) | 1,337,570 (1,337,445–1,337,598) | +0.01% |
| 格子路 | 累計要求量 (B) | 239,253,975 (239,251,839–239,257,973) | 239,526,945 (239,524,112–239,529,021) | +0.11% |
| 格子路 | ピークの増分 (B) | 60,164,405 | 60,164,405 | +0.00% |
| 格子路 | 終了時の増分 (B) | 36,140,575 | 36,140,575 | +0.00% |
| 格子路 | 最大 RSS (KiB) | 95,916 (95,688–95,932) | 94,668 (94,648–94,684) | -1.30% |
| 編集 | 確保と再確保の回数 | 2,739 | 2,739 | +0.00% |
| 編集 | 累計要求量 (B) | 699,071 | 699,071 | +0.00% |
| 編集 | ピークの増分 (B) | 377,108 | 377,108 | +0.00% |
| 編集 | 終了時の増分 (B) | 161,479 | 161,479 | +0.00% |
| 編集 | 最大 RSS (KiB) | 22,844 (22,828–22,880) | 22,508 (22,500–22,748) | -1.47% |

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
| 既定 | 花とグラフ | 198.664 (175.657–222.484) | 179.544 (163.596–337.437) | -9.62% | -16.863 | 5/6 |
| 既定 | 花とグラフ ユーザー CPU | 183.379 (159.679–197.846) | 168.617 (152.363–190.028) | -8.05% | -9.712 | 5/6 |
| 既定 | 花とグラフ システム CPU | 13.966 (4.133–55.489) | 5.851 (0.000–169.304) | -58.11% | -11.893 | 4/6 |
| 既定 | 格子路 | 170.849 (166.165–179.805) | 178.025 (167.365–362.626) | +4.20% | +7.479 | 1/6 |
| 既定 | 格子路 ユーザー CPU | 168.562 (160.715–178.464) | 170.159 (148.551–197.347) | +0.95% | +0.832 | 2/6 |
| 既定 | 格子路 システム CPU | 1.871 (0.000–8.052) | 11.944 (0.000–186.002) | +538.20% | +9.888 | 0/6 |
| 既定 | 編集 | 0.444 (0.428–0.500) | 0.412 (0.376–0.431) | -7.05% | -0.030 | 5/6 |
| 既定 | 編集前の初回検査 | 10.214 (9.564–11.242) | 10.044 (9.954–11.098) | -1.66% | -0.126 | 4/6 |
| 無効 | 花とグラフ | 160.452 (151.925–172.370) | 162.850 (152.917–182.399) | +1.49% | +7.272 | 2/6 |
| 無効 | 花とグラフ ユーザー CPU | 152.141 (146.137–164.048) | 158.152 (152.539–166.209) | +3.95% | +4.489 | 1/6 |
| 無効 | 花とグラフ システム CPU | 9.802 (0.000–19.963) | 3.880 (0.000–16.121) | -60.42% | -7.886 | 4/6 |
| 無効 | 格子路 | 177.405 (166.182–191.008) | 179.261 (163.516–197.932) | +1.05% | +0.714 | 2/6 |
| 無効 | 格子路 ユーザー CPU | 169.173 (157.591–175.231) | 174.258 (163.472–177.890) | +3.01% | +3.633 | 0/6 |
| 無効 | 格子路 システム CPU | 5.779 (0.000–28.209) | 5.954 (0.008–19.994) | +3.02% | +0.185 | 2/6 |
| 無効 | 編集 | 0.435 (0.369–0.487) | 0.406 (0.342–0.483) | -6.83% | -0.011 | 4/6 |
| 無効 | 編集前の初回検査 | 9.876 (9.476–10.267) | 10.171 (9.638–10.653) | +2.99% | +0.382 | 2/6 |

## 比較条件

基準は `af03e4d7a3`。同じ基準に各版の `crates/yu-core/src` の変更を載せた。
初版は `f509081a8c..4b7df48c63`、項目照合版は `f509081a8c..87dd68a615`、最終版は `f509081a8c..363a2c3bea` に対応する。計測用のビルド開始後に加えた
テストの差分を除き、各段階の実装は対応する公開用の差分と同じ。
公開前に `f509081a8c` に載せ直し、実装とテストの差分が同じことを確認した。
並行作業の組版変更とリストの型推論の変更は計測に含めず、公開用の版で下記の回帰検査を実行した。
実時間とメモリは CPU 8 に固定した。
開始前に CPU 8 と 9 の負荷が 4 秒連続で各 15% 以下であり、全体の負荷が 5.2 コアを下回ることを確認した。

命令計測、時間計測、確保計数を分け、原稿と編集の結果を版ごとに別プロセスで比較するため、了承済みの拡張枠内で
155 起動、計時 600 秒を上限とした。実績は 108 起動（Callgrind 8、Python 4、時間計測の子 24、メモリ計測の子 36 と GNU time 36）、計時合計 128.969 秒。
ビルド、正しさの検査、負荷待ち、集計は含めない。計測データには時間の系列番号 `trial=1`、メモリの組番号 `sample=1..3` と
THP の設定（`default` または `off`）を付けた。

## 回帰検査

計測用の 4 版で、143 入力の構文木イベント 345,966 件、診断 87 件、回復 64 件を含む出力がバイト単位で一致し、
位置のテスト 3 件も成功した。型や診断範囲を含む 8 ケース、連続編集の受理と棄却各 192 件、
編集後の実行結果、両原稿のコンパイル結果、HTML、PDF が一致した。
`tools/census/yumark_graphics.py` で小数の座標、スコープ、ラベル、更新と回復を検査した。

公開用 `363a2c3bea` で、下記の単体テスト 437 件、`script_rows` 1,104 件、
その他の結合テスト 37 組 953 件に成功した。合計 2,494 件成功、失敗 0 件、無視 15 件。
書式、依存関係、ワークスペースおよび既定機能を外した `yu-core` のチェックに成功した。
公開用のワークスペースの検査では `typeset/tex_symbols.rs` の `letter`、計測用の `math_pdf` のビルドでは
`scene/array.rs` と `scene/graphic.rs` に未使用の警告が出た。いずれも変更対象外。
ワークスペース全体のテストと Lean のビルドは実施していない。

- 各宛先の最初の入力元と残りの集合を持つ旧実装をテスト内に置いた。640 回の追加を先頭から 0–640 回まで行い、
  641 通りの各区切りで新規判定と診断用の辺の列を照合した。途中で宛先が増える場合も含む。
  さらに 4 か所に 80 個ずつ異なる入力を加え、その後に重複と新しい入力を混ぜた。
- 項目名を逆順に挿入した 0、1、2、11、12、73 項目のレコードを使い、展開後の子番号、値の辺の順序、
  展開前の表が変わらないことを検査した。元の子番号を共有していても展開先の子は重ならない。
- 6 つの項目名の部分集合を両端にとる全 4,096 通りで、名前の検索だけで得た結果と比較した。
  `any`、書き込みの逆方向の辺、欠落した項目の順序も含めた。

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
実測では変更後の版を作るときに旧版のビルド先を複製し、`cargo clean --release -p yu-core` の後に再ビルドした。
以下では空のビルド先から作る。比較用ツールは 4 版を Rowan にリンクする。
実行後は作業用の差分だけを外し、各作業ツリーを `git worktree remove` で取り外せる。

```bash
set -eu -o pipefail
ulimit -s 65536
d=$(realpath notes/verification/2026-12-27-incoming-fields)
n=notes/verification/2026-12-27-rowan-comparison
w=$(mktemp -d)
export YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
mkdir "$w/fonts"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
  ln -s "$(kpsewhich "$f")" "$w/fonts/$f"
done
sed '/then tree=yu_index_tree; fi/d' "$n/link.sh" > "$w/link.sh"
git worktree add --detach "$w/before" af03e4d7a3
git worktree add --detach "$w/middle" af03e4d7a3
git worktree add --detach "$w/fields" af03e4d7a3
git worktree add --detach "$w/after" af03e4d7a3
git diff --binary f509081a8c 4b7df48c63 -- crates/yu-core/src | git -C "$w/middle" apply
git diff --binary f509081a8c 87dd68a615 -- crates/yu-core/src | git -C "$w/fields" apply
git diff --binary f509081a8c 363a2c3bea -- crates/yu-core/src | git -C "$w/after" apply
cd "$w/before"
for version in before middle fields after; do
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
python3 -B - "$w" > "$w/profile.jsonl" <<'PROFILE'
from pathlib import Path
import json, sys
for task in ("graphics", "paths"):
    for version in ("before", "middle", "fields", "after"):
        row = dict(task=task, version=version)
        lines = (Path(sys.argv[1]) / f"{task}-{version}.cg-text").read_text().splitlines()
        for name in ("Graph>::align_products", "Graph>::solve", "Driver>::solve_with",
                     "Prelude>::compile_body", "PROGRAM TOTALS"):
            key = ("rows::graph::" if name.startswith("Graph") else "") + name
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
cd - > /dev/null
git diff --binary f509081a8c 363a2c3bea -- crates/yu-core/src | git -C "$w/after" apply -R
git diff --binary f509081a8c 4b7df48c63 -- crates/yu-core/src | git -C "$w/middle" apply -R
git diff --binary f509081a8c 87dd68a615 -- crates/yu-core/src | git -C "$w/fields" apply -R
git worktree remove "$w/middle"
git worktree remove "$w/fields"
git worktree remove "$w/after"
git worktree remove "$w/before"
```
