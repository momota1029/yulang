# 型の形を統合するときに共通のキー列と既存の表を使う

2 本の YuMark 原稿で `Classes::merge` が行う項目名の検索を 93.20% と 92.71% 減らした。
空レコードの表を省く変更を含め、同関数の実行命令数は 15.75% と 15.06% 減った。
記録した項目表の組だけを再生すると、時間の中央値は花とグラフで 0.511 ms から 0.378 ms、
格子路で 0.480 ms から 0.386 ms に短縮した。

- 初版と比べると、空レコード用の領域を省いた最終版は統合と閉包の命令数をさらに減らしたが、
  `Graph::align_products` 全体の命令数は初版より多い。どちらも旧版を下回り、
  既定のメモリ計測で最終版のほうが確保回数と累計要求量が少なかったため、最終版を採用した。
  旧版と比べて原稿の累計要求量は 328,153 バイトと 324,038 バイト減った。
  生存バイト数のピークは変わらず、プロセスの最大 RSS は花とグラフで 1.88% 増え、格子路で 0.11% 減った。
- `Prelude::compile_body` の命令数の減少は 0.18% と 0.09% にとどまった。
  コンパイル時間の中央値の変化は既定で +0.07% と −18.77%、巨大ページ無効では −0.29% と +3.15%。
  格子路は既定でシステム CPU 時間の中央値も 53.681 ms から 9.780 ms に変わり、条件によって結果が逆転した。
  1,024 関数の編集時間の変化は既定で −0.36%、巨大ページ無効で +4.91%。
  今回の測定では原稿全体や編集の安定した短縮は確認できない。

## 統合で省ける処理

[前回](../2026-12-27-incoming-fields/)残った [`Classes::merge`](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/shape.rs)
からの検索を調べた。宣言の検査範囲、子の等式を解く順、最初の失敗と代表の選択を変えずに、
[共有する項目表](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/product/ports.rs)の読み書きを減らした。

- 初版では、固定された `any` の表がなく、左右の項目数とキー列が等しいとき、値を順に組にして待ち行列にまとめて追加する。
  キー列が一致すれば、先頭のキーで判定するタプルとレコードの区別も、タプルの要素数も一致する。
  同じ子番号が複数のキーに現れても、等式はキーごとに追加する。
- 右の表が左より大きく、`Rc::get_mut` で右を単独で更新できるなら、左を順に読んで右の領域に結果を作る。
  共通部分はどちらから読んでもキー順が同じ。共通の項目は左の子を残して左から右への等式を積む。
  片側でも固定の `any` なら等式を積まず、左、右の順で最初の固定の子を残す。
  その他の場合は従来どおり、左の表が変わるまで共有を保つ。型や値の向きは表の所有者に依存しない。
- 最終版では空レコードを `Product(None)` として記録する。未知の型と区別し、タプルとの統合は棄却する。
  非空のレコードとの統合では既存の表の番号を受け継ぐ。スプレッドで項目が届いた場合に限り、
  受け手の代表に新しい表を割り当てる。閉包を求めた後の循環検査では子がない空レコードを探索しない。

左右の項目数を L、R とし、名前の比較と複製を 1 回と数える。
同じキー列の検査と子の追加には O(R)、長さが等しくキーが異なる場合は従来の検索の前に最大 R 回の比較が加わる。
右の領域を使える場合の検索と挿入は O(L log(R + L + 1))、左の表を使う場合は O(R log(R + L + 1)) に
共有表を初めて更新するときの O(L) が加わる。実際にはキーの長さに応じた費用もある。
形の表を作るとき、非空の表の数に応じて配列を伸ばす。空レコードが少ない入力では従来の一括確保より再確保が増え得る。

[ShapeProducts.lean](../../../lean/Yulang/ShapeProducts.lean) は共通のキーで等式を作るモデルと、
重なりがない場合・右の全キーが既にある場合の補題を含む。固定の `any`、Rust の領域の使い回し、
空レコードの表の確保を扱う証明は今回追加していない。

## 実際に統合した表

花とグラフ（`examples/yumark_graphics/main.yu`、3,240 バイト）と格子路（`examples/yumark_paths/main.yu`、3,890 バイト）を使った。
旧版のデバッグビルドに[入力の記録](capture.py)を一時的に加え、左右の項目表、共有状態、子番号、固定の `any` を採取した。
このビルドと、計測した各 release 版で PDF の内容が一致した。
[集計](stats.py)と[記録](stats.jsonl)の `new_` で始まる値は、旧版が受け取った各組に新しい規則を適用した回数。

| 原稿 | 表の組 | 両方空 | 両方非空 | 非空でキー列一致 | 統合時の表の複製（旧 → 新） |
| --- | ---: | ---: | ---: | ---: | ---: |
| 花とグラフ | 18,919 | 16,249 | 2,575 | 2,348 | 177 → 97 |
| 格子路 | 18,988 | 16,075 | 2,818 | 2,498 | 192 → 112 |

両原稿とも非空の表の統合時に固定の `any` の表はなかった。この経路は単体テストで検査した。
[Callgrind の集計](calls.py)は CPU 12 で原稿・版ごとに 1 回 PDF を生成した際の直接呼び出しを数えた。
[呼び出しの記録](calls.jsonl)の検索は統合時の `search_tree` と `get_mut` の和で、挿入内部の探索は含まない。
複製は `FieldPorts::edit` からの `clone_from_ref_in` で、統合以外も含む。インライン化された呼び出しは現れない。

| 原稿 | 操作 | 旧版 | 初版 | 最終版 | 旧版比 |
| --- | --- | ---: | ---: | ---: | ---: |
| 花とグラフ | 項目名の検索 | 11,266 | 766 | 766 | -93.20% |
| 花とグラフ | 挿入 | 1,244 | 564 | 564 | -54.66% |
| 花とグラフ | 全編集での表の複製 | 221 | 141 | 141 | -36.20% |
| 花とグラフ | 待ち行列の拡張呼び出し | 2,314 | 648 | 648 | -72.00% |
| 格子路 | 項目名の検索 | 11,577 | 844 | 844 | -92.71% |
| 格子路 | 挿入 | 1,307 | 627 | 627 | -52.03% |
| 格子路 | 全編集での表の複製 | 236 | 156 | 156 | -33.90% |
| 格子路 | 待ち行列の拡張呼び出し | 2,397 | 706 | 706 | -70.55% |

[実行命令数](profile.jsonl)は Callgrind の Ir。各関数で呼び出し先を含めた値を示す。行どうしを合算できない。
`Classes::merge` の計数にはレコードとタプル以外の型の統合も含まれる。

| 原稿 | 対象 | 旧版 | 初版 | 最終版 | 旧版比 |
| --- | --- | ---: | ---: | ---: | ---: |
| 花とグラフ | `Classes::merge` | 13,885,325 | 12,011,801 | 11,699,017 | -15.75% |
| 花とグラフ | `Classes::close` | 17,029,781 | 16,758,423 | 16,394,621 | -3.73% |
| 花とグラフ | `Graph::align_products` | 92,506,075 | 90,696,313 | 91,326,691 | -1.27% |
| 花とグラフ | `Graph::solve` | 179,997,556 | 178,155,751 | 178,419,906 | -0.88% |
| 花とグラフ | `Driver::solve_with` | 394,183,709 | 392,331,174 | 392,738,547 | -0.37% |
| 花とグラフ | `Prelude::compile_body` | 1,084,003,861 | 1,081,681,648 | 1,082,104,479 | -0.18% |
| 花とグラフ | PDF 作成全体 | 1,382,531,538 | 1,380,250,111 | 1,380,525,654 | -0.15% |
| 格子路 | `Classes::merge` | 14,402,144 | 12,554,374 | 12,232,704 | -15.06% |
| 格子路 | `Classes::close` | 17,758,705 | 17,488,544 | 17,141,389 | -3.48% |
| 格子路 | `Graph::align_products` | 96,672,535 | 94,880,143 | 95,580,837 | -1.13% |
| 格子路 | `Graph::solve` | 188,385,490 | 186,629,867 | 186,947,013 | -0.76% |
| 格子路 | `Driver::solve_with` | 395,478,771 | 393,822,603 | 394,306,327 | -0.30% |
| 格子路 | `Prelude::compile_body` | 1,189,871,819 | 1,188,588,045 | 1,188,790,286 | -0.09% |
| 格子路 | PDF 作成全体 | 1,699,166,617 | 1,697,967,933 | 1,698,007,435 | -0.07% |

## 項目表の統合だけを測る

[再生用コード](replay.rs)を[版ごとにビルド](replay.py)して、記録した組を元の順で再生した。
`Classes::new` で各組を 2 端点の独立した状態に戻し、共有の有無、項目名、子番号、固定の `any` を再現する。
実装から直接読み込むのは形の処理と項目表。使わない他の型の定義や、2 端点を渡すためのマップは簡略化した。
入力の復元と構築は計測外。子の等式用の待ち行列は容量を先に確保し、根の探索は独立な端点から始める。
計測範囲は全組を一度ずつ `Classes::merge` するループで、等式を解く時間や他の型を統合する時間は含まない。
実際の推論では木の構築履歴、共有関係、親のつながりや待ち行列の拡張も影響する。

[比較](pairs.py)は CPU 8、巨大ページ無効、予熱 1 回と本測定 3 回を開始順を変えて 2 組、各版計 6 回。
予熱時に各組の成功・失敗、統合後の表、生成した等式列を照合した。
[全記録](merge.jsonl)は ns、表は ms で中央値（最小–最大）と、各候補と同時に測った旧版との比較を示す。
[予備測定](pilot.jsonl)では `Classes::new` の代わりに旧版の添字 0 と 1 を直接設定して初版のみを比較した。
最終版では空レコードに添字がないため、両比較を共通の初期化で測り直した。予備値は表に混ぜていない。

| 原稿 | 比較 | 旧版 | 比較対象 | 変化率 | 短縮 |
| --- | --- | ---: | ---: | ---: | ---: |
| 花とグラフ | 初版 | 0.573 (0.508–1.313) | 0.459 (0.394–1.228) | -19.91% | 5/6 |
| 格子路 | 初版 | 0.555 (0.512–1.209) | 0.448 (0.433–0.454) | -19.41% | 6/6 |
| 花とグラフ | 最終版 | 0.511 (0.426–1.091) | 0.378 (0.325–1.108) | -25.96% | 5/6 |
| 格子路 | 最終版 | 0.480 (0.467–0.524) | 0.386 (0.302–1.150) | -19.42% | 4/6 |

## コンパイル中のメモリ

[各プロセスの記録](memory.jsonl)から、THP の設定ごとに 3 組の中央値と最小–最大を示す。一致した値は 1 個だけ記した。
原稿は標準環境の準備後からコンパイル結果を返すまで、編集は初回検査の後から編集結果を返すまでを計数した。
Rust のグローバルアロケータで確保と再確保を数え、累計要求量には再確保後のサイズを加えた。
ピークと終了時の増分は開始時の生存バイト数を引いた。最大 RSS は GNU time が記録したプロセス全体の値で、
計数範囲外の処理やアロケータが保持するページも含む。

### 初版と旧版の比較（既定設定）

| 対象 | 計測値 | 旧版 | 初版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | 確保と再確保の回数 | 1,213,328 (1,213,250–1,213,404) | 1,212,051 (1,212,043–1,212,086) | -0.11% |
| 花とグラフ | 累計要求量 (B) | 202,767,585 (202,760,189–202,770,747) | 202,619,399 (202,614,942–202,620,583) | -0.07% |
| 花とグラフ | ピークの増分 (B) | 46,993,384 | 46,993,384 | +0.00% |
| 花とグラフ | 終了時の増分 (B) | 27,353,416 | 27,353,416 | +0.00% |
| 花とグラフ | 最大 RSS (KiB) | 91,924 (83,896–92,076) | 97,980 (94,816–98,288) | +6.59% |
| 格子路 | 確保と再確保の回数 | 1,337,517 (1,337,437–1,337,552) | 1,336,405 (1,336,402–1,336,558) | -0.08% |
| 格子路 | 累計要求量 (B) | 239,527,632 (239,524,100–239,531,741) | 239,388,949 (239,380,926–239,393,309) | -0.06% |
| 格子路 | ピークの増分 (B) | 60,164,403 | 60,164,403 | +0.00% |
| 格子路 | 終了時の増分 (B) | 36,140,575 | 36,140,575 | +0.00% |
| 格子路 | 最大 RSS (KiB) | 100,872 (100,676–100,880) | 100,872 (100,668–100,984) | +0.00% |
| 編集 | 確保と再確保の回数 | 2,739 | 2,739 | +0.00% |
| 編集 | 累計要求量 (B) | 699,071 | 699,071 | +0.00% |
| 編集 | ピークの増分 (B) | 377,108 | 377,108 | +0.00% |
| 編集 | 終了時の増分 (B) | 161,479 | 161,479 | +0.00% |
| 編集 | 最大 RSS (KiB) | 35,688 (35,652–35,732) | 35,632 (35,540–35,932) | -0.16% |

### 最終版と旧版の比較（既定設定）

| 対象 | 計測値 | 旧版 | 新版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | 確保と再確保の回数 | 1,213,328 (1,213,250–1,213,404) | 1,211,803 (1,211,770–1,211,909) | -0.13% |
| 花とグラフ | 累計要求量 (B) | 202,767,585 (202,760,189–202,770,747) | 202,439,432 (202,436,048–202,439,683) | -0.16% |
| 花とグラフ | ピークの増分 (B) | 46,993,384 | 46,993,384 | +0.00% |
| 花とグラフ | 終了時の増分 (B) | 27,353,416 | 27,353,416 | +0.00% |
| 花とグラフ | 最大 RSS (KiB) | 91,924 (83,896–92,076) | 93,652 (88,896–94,020) | +1.88% |
| 格子路 | 確保と再確保の回数 | 1,337,517 (1,337,437–1,337,552) | 1,336,284 (1,336,185–1,336,350) | -0.09% |
| 格子路 | 累計要求量 (B) | 239,527,632 (239,524,100–239,531,741) | 239,203,594 (239,202,913–239,207,449) | -0.14% |
| 格子路 | ピークの増分 (B) | 60,164,403 | 60,164,403 | +0.00% |
| 格子路 | 終了時の増分 (B) | 36,140,575 | 36,140,575 | +0.00% |
| 格子路 | 最大 RSS (KiB) | 100,872 (100,676–100,880) | 100,764 (100,708–109,460) | -0.11% |
| 編集 | 確保と再確保の回数 | 2,739 | 2,739 | +0.00% |
| 編集 | 累計要求量 (B) | 699,071 | 699,071 | +0.00% |
| 編集 | ピークの増分 (B) | 377,108 | 377,108 | +0.00% |
| 編集 | 終了時の増分 (B) | 161,479 | 161,479 | +0.00% |
| 編集 | 最大 RSS (KiB) | 35,688 (35,652–35,732) | 35,844 (35,672–36,000) | +0.44% |

### mimalloc の巨大ページ利用を無効にした補足測定

| 対象 | 計測値 | 旧版 | 新版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | 確保と再確保の回数 | 1,213,178 (1,213,145–1,213,371) | 1,211,835 (1,211,800–1,211,865) | -0.11% |
| 花とグラフ | 累計要求量 (B) | 202,766,033 (202,762,355–202,767,766) | 202,440,292 (202,439,504–202,441,099) | -0.16% |
| 花とグラフ | ピークの増分 (B) | 46,993,384 | 46,993,384 | +0.00% |
| 花とグラフ | 終了時の増分 (B) | 27,353,416 | 27,353,416 | +0.00% |
| 花とグラフ | 最大 RSS (KiB) | 80,420 (80,356–80,580) | 83,444 (81,064–83,456) | +3.76% |
| 格子路 | 確保と再確保の回数 | 1,337,559 (1,337,387–1,337,733) | 1,336,401 (1,336,120–1,336,481) | -0.09% |
| 格子路 | 累計要求量 (B) | 239,525,634 (239,521,780–239,529,127) | 239,207,606 (239,204,214–239,213,453) | -0.13% |
| 格子路 | ピークの増分 (B) | 60,164,403 | 60,164,403 | +0.00% |
| 格子路 | 終了時の増分 (B) | 36,140,575 | 36,140,575 | +0.00% |
| 格子路 | 最大 RSS (KiB) | 94,492 (94,424–94,500) | 94,584 (94,372–94,740) | +0.10% |
| 編集 | 確保と再確保の回数 | 2,739 | 2,739 | +0.00% |
| 編集 | 累計要求量 (B) | 699,071 | 699,071 | +0.00% |
| 編集 | ピークの増分 (B) | 377,108 | 377,108 | +0.00% |
| 編集 | 終了時の増分 (B) | 161,479 | 161,479 | +0.00% |
| 編集 | 最大 RSS (KiB) | 22,708 (22,664–22,728) | 22,712 (22,656–22,804) | +0.02% |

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
| 既定 | 花とグラフ | 174.066 (166.528–261.729) | 174.191 (171.938–207.493) | +0.07% | -1.889 | 4/6 |
| 既定 | 花とグラフ ユーザー CPU | 162.113 (158.825–182.446) | 158.650 (150.665–166.859) | -2.14% | -4.200 | 3/6 |
| 既定 | 花とグラフ システム CPU | 11.352 (0.000–79.242) | 14.204 (0.000–56.720) | +25.12% | +0.005 | 3/6 |
| 既定 | 格子路 | 233.465 (185.922–267.831) | 189.645 (176.596–366.917) | -18.77% | -15.102 | 4/6 |
| 既定 | 格子路 ユーザー CPU | 177.296 (155.877–198.279) | 177.078 (172.673–195.386) | -0.12% | -2.782 | 4/6 |
| 既定 | 格子路 システム CPU | 53.681 (0.000–83.939) | 9.780 (0.002–171.466) | -81.78% | -14.241 | 3/6 |
| 既定 | 編集 | 0.465 (0.399–0.573) | 0.463 (0.429–0.621) | -0.36% | -0.019 | 4/6 |
| 既定 | 編集前の初回検査 | 10.377 (9.592–12.400) | 10.550 (9.922–12.149) | +1.67% | +0.166 | 3/6 |
| 無効 | 花とグラフ | 174.626 (170.686–206.099) | 174.125 (160.030–198.296) | -0.29% | -0.501 | 3/6 |
| 無効 | 花とグラフ ユーザー CPU | 167.092 (158.917–178.526) | 165.240 (158.637–174.431) | -1.11% | -3.679 | 3/6 |
| 無効 | 花とグラフ システム CPU | 6.003 (0.000–31.533) | 5.934 (0.087–23.827) | -1.14% | -0.069 | 3/6 |
| 無効 | 格子路 | 190.540 (173.186–209.082) | 196.551 (162.872–212.642) | +3.15% | +4.639 | 3/6 |
| 無効 | 格子路 ユーザー CPU | 177.257 (168.337–185.586) | 175.902 (162.682–204.507) | -0.76% | -1.274 | 3/6 |
| 無効 | 格子路 システム CPU | 4.243 (0.000–36.047) | 7.864 (0.000–28.000) | +85.35% | -1.974 | 3/6 |
| 無効 | 編集 | 0.500 (0.453–0.616) | 0.524 (0.455–0.545) | +4.91% | -0.004 | 3/6 |
| 無効 | 編集前の初回検査 | 10.809 (10.252–11.241) | 10.834 (10.037–11.658) | +0.24% | +0.509 | 2/6 |

## 比較条件

基準は `e10541aeb7`。同じ基準に各版の `crates/yu-core/src` の変更を載せた。
初版は `6abf17594b..da0f764e2a`、最終版は `6abf17594b..ce651a9eca` に対応する。
公開前に `6abf17594b` に載せ直し、実装とテストの差分が同じことを確認した。
並行作業の組版変更は計測に含めず、公開用の版で下記の回帰検査を実行した。
入力採取と命令計測は CPU 12、実時間とメモリは CPU 8 に固定した。
開始前に CPU 8 と 9 の負荷が 4 秒連続で各 15% 以下であり、全体の負荷が 5.2 コアを下回ることを確認した。

命令計測、時間計測、確保計数を分け、原稿と編集の結果を版ごとに別プロセスで比較するため、了承済みの拡張枠内で
155 起動、計時 600 秒を上限とした。実績は 153 起動（Callgrind 6、入力採取 2、統合単独の予備と本測定 27、Python 4、時間計測の子 24、メモリ計測の子 45 と GNU time 45）、計時合計 128.140 秒。
ビルド、正しさの検査、負荷待ち、集計は含めない。計測データには時間の系列番号 `trial=1`、メモリの組番号 `sample=1..3` と
THP の設定（`default` または `off`）を付けた。

## 回帰検査

計測用の 3 版で、143 入力の構文木イベント 345,966 件、診断 87 件、回復 64 件を含む出力がバイト単位で一致し、
位置のテスト 3 件も成功した。型や診断範囲を含む 8 ケース、連続編集の受理と棄却各 192 件、
編集後の実行結果、両原稿のコンパイル結果、HTML、PDF が一致した。
`tools/census/yumark_graphics.py` で小数の座標、スコープ、ラベル、更新と回復を検査した。

公開用 `ce651a9eca` で、下記の単体テスト 440 件、`script_rows` 1,104 件、
その他の結合テスト 37 組 953 件に成功した。合計 2,497 件成功、失敗 0 件、無視 15 件。
書式、依存関係、ワークスペースおよび既定機能を外した `yu-core` のチェックに成功した。
公開用のワークスペースの検査では `typeset/tex_symbols.rs` の `letter`、計測用の `math_pdf` のビルドでは
`scene/array.rs` と `scene/graphic.rs` に未使用の警告が出た。いずれも変更対象外。
ワークスペース全体のテストと Lean のビルドは実施していない。

- 4 キーそれぞれを「なし・通常・固定の `any`」とした左右 6,561 通りを、共有ありとなしで照合した。
  統合後の表、既存の待ち行列に続く子の等式、共有元の不変性を検査した。
- タプルの長さと種類、24 項目のタプルの順序を調べた。
  空レコードとタプルの衝突を両方向で検査し、空レコード同士を統合した後、
  スプレッドで届いた項目が別の組に漏れないことを確かめた。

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
以下では空のビルド先から作る。比較用ツールは 3 版を Rowan にリンクする。
実行後は作業用の差分だけを外し、各作業ツリーを `git worktree remove` で取り外せる。

```bash
set -eu -o pipefail
ulimit -s 65536
d=$(realpath notes/verification/2026-12-27-merge-shapes)
n=notes/verification/2026-12-27-rowan-comparison
w=$(mktemp -d)
export YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
mkdir "$w/fonts"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
  ln -s "$(kpsewhich "$f")" "$w/fonts/$f"
done
sed '/then tree=yu_index_tree; fi/d' "$n/link.sh" > "$w/link.sh"
git worktree add --detach "$w/before" e10541aeb7
git worktree add --detach "$w/first" e10541aeb7
git worktree add --detach "$w/after" e10541aeb7
git diff --binary 6abf17594b da0f764e2a -- crates/yu-core/src | git -C "$w/first" apply
git diff --binary 6abf17594b ce651a9eca -- crates/yu-core/src | git -C "$w/after" apply
cd "$w/before"
for version in before first after; do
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
    for version in ("before", "first", "after"):
        row = dict(task=task, version=version)
        lines = (Path(sys.argv[1]) / f"{task}-{version}.cg-text").read_text().splitlines()
        for name in ("Classes>::merge", "Classes>::close", "Graph>::align_products", "Graph>::solve", "Driver>::solve_with",
                     "Prelude>::compile_body", "PROGRAM TOTALS"):
            key = ("rows::graph::" if name.startswith("Graph") else "rows::shape::" if name.startswith("Classes") else "") + name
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
git worktree add --detach "$w/trace" e10541aeb7
(cd "$w/trace"
  python3 -B "$d/capture.py"
  git diff --binary > "$w/capture.patch"
  CARGO_TARGET_DIR="$w/dev" cargo build -j 4 --locked -p yu-core --features syntax,pdf --example math_pdf
  for task in graphics paths; do
    dest="$w/$task-trace"
    time timeout 70 taskset -c 12 "$w/dev/debug/examples/math_pdf" --flow "examples/yumark_$task/main.yu" "$dest.pdf" 2>"$dest.log"
    grep '^SHAPES ' "$dest.log" > "$dest.txt"
    cmp "$w/$task-before.pdf" "$dest.pdf"
  done
  git apply -R "$w/capture.patch")
git worktree remove "$w/trace"
python3 -B "$d/stats.py" "$w/"*-trace.txt > "$w/stats.jsonl"
for version in before first after; do
  (cd "$w/$version" && python3 -B "$d/replay.py" "$w" "$version")
done
for version in first after; do
  wait_for_cpu
  time timeout 70 taskset -c 8 python3 -B "$d/pairs.py" "$w" "$version" > "$w/paired-$version.jsonl"
done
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
        versions = ("after", "first", "before") if reverse else ("before", "first", "after")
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
sed 's/"first", //g; s/os.environ.pop("MIMALLOC_ALLOW_THP", None)/os.environ["MIMALLOC_ALLOW_THP"] = "0"/' \
  "$w/memory.py" > "$w/off-memory.py"
wait_for_cpu
time timeout 160 taskset -c 8 python3 -B "$w/off-memory.py" "$w" > "$w/off-memory.jsonl"
cd - > /dev/null
git diff --binary 6abf17594b ce651a9eca -- crates/yu-core/src | git -C "$w/after" apply -R
git diff --binary 6abf17594b da0f764e2a -- crates/yu-core/src | git -C "$w/first" apply -R
git worktree remove "$w/first"
git worktree remove "$w/after"
git worktree remove "$w/before"
```
