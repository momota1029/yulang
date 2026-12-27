# 型注釈のない部分木を飛ばし、同じ注釈で宣言元を引き直す回数を減らす

YuMark 原稿 2 本で、`Prelude::compile_body` の実行命令数が花とグラフで 3.45%、格子路で 3.16% 減った。
局所的な型名検査で 92% 以上、値束縛の関数型の検査で 97% 以上を削減し、型の宣言元を探す回数もほぼ半減した。
両方の変更がそれぞれコンパイル本体の命令数を減らしたので採用した。

- 既定設定のコンパイル時間の中央値は 9.44% と 17.80% 短くなった。ただし格子路の旧版のシステム CPU 時間は
  0–344 ms に広がっている。巨大ページを無効にすると、短縮は 1.17% と 0.31% に縮まり、各原稿で新版が短いのは 6 組中 3 組。
  今回の実時間から安定した短縮率は判断できない。
- 既定設定の累計要求量は 1,123,687 バイトと 1,079,846 バイト減った。生存バイト数のピークの増分は
  3,744 バイトと 3,392 バイト増えた。1,024 関数の編集でも確保が 1 回、累計要求量が 16 バイト増えた。
- 編集は既定設定の最初の 6 組で 16.49% 遅くなったため、同一の編集だけを追加で測った。
  合計 30 組では既定設定で 4.58% 遅く、巨大ページ無効で 3.52% 速かった。既定設定で小さな退行の可能性が残る。
  この入力は型注釈を含まない。多数の注釈に先行する編集で位置を更新する費用は未計測。

## 構文木で省ける処理

[前回の項目表の統合](../2026-12-27-merge-shapes/)に続き、今回も未使用の宣言を含む検査を対象とした。
花とグラフ（`examples/yumark_graphics/main.yu`、3,240 バイト）と格子路（`examples/yumark_paths/main.yu`、3,890 バイト）を使った。

1. [構文木の変換](../../../crates/yu-core/src/effect/nominal/syntax/surface.rs)の既存の走査で、
   `PatternTypeAnnotation` の開始バイト位置を出現順に記録する。同じ位置の値でも別ファイルの注釈を参照しないよう、
   リンク先では各ファイルのルートと組にして持つ。インラインモジュールには囲むファイルの位置を使う。
   同じ字句種を保つ[単一トークンの編集](../../../crates/yu-core/src/effect/nominal/syntax/surface/edit.rs)では、
   長さが変わるときだけ後続の位置をずらす。直前の版が持つ位置は変えない。
2. [宣言ごとの検査](../../../crates/yu-core/src/effect/nominal/syntax/script.rs)のうち、
   局所的な型名の解決と値束縛の関数型の検査は、どちらもパターンの型注釈を必要とする。
   検査の段階、宣言の順序、除外する構文は従来どおりとし、注釈のない宣言をそれぞれの段階で飛ばす。
   [木の走査](../../../crates/yu-core/src/effect/nominal/syntax/script/bindings/dependencies/walk.rs)は
   次の注釈を含まない部分木に降りない。子を読み飛ばしても、次の節点の開始位置まで注釈列を進められる。
   位置情報のない木は全走査する。依存関係の読み取りは注釈以外にも必要なので従来の走査を使う。
3. [型の照合](../../../crates/yu-core/src/effect/nominal/syntax/script/product.rs)、
   [推論グラフへの注釈の反映](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/source.rs)、
   [列の形の判定](../../../crates/yu-core/src/effect/nominal/syntax/script/lists/columns.rs)では、
   同じ型構文の検査中に宣言元のスコープを借りて再利用する。再帰先の型では改めて解決する。
   [局所名の解決](../../../crates/yu-core/src/effect/nominal/syntax/script/text.rs)では
   ルートを一度求め、コンソールの名前が見えるファイルに限ってその表を先に引く。

ファイル中の注釈数を A とすると、位置の記録に O(A) の追加時間と領域を使う。
各宣言ではルートまでの深さに加えて O(log(A + 1)) で注釈の区間を求める。
区間中の注釈を一度ずつ進め、訪ねた節点で直接の子とトークンを順に調べる。注釈が密なときは全走査と同じく木の大きさに比例する。
単一トークンの長さが変わり後続の注釈があれば、共有列の複製を含め O(A) の追加費用がかかる。
スコープ検索の深さや読み込み済みのモジュール数に対する計算量は従来どおりで、同じ検索の回数を減らした。

## 呼び出し回数と実行命令数

CPU 12 で原稿・版ごとに 1 回、Callgrind 下で PDF を作成した。初版は注釈位置による走査の削減まで、
最終版はスコープ検索の変更も含む。[集計スクリプト](calls.py)では末尾の `'2` などの再帰番号をまとめ、
記録された関数間の直接呼び出しを数えた。インライン化された処理は個別に数えられない。
[呼び出し記録](calls.jsonl)の `next_annotated` は新しい走査の入口で、内部で `Walk::next` を呼ぶ。

| 対象 | 花とグラフ 旧版 → 最終版 | 格子路 旧版 → 最終版 |
| --- | ---: | ---: |
| `Walk::next` | 190,685 → 67,162 | 183,852 → 65,105 |
| うち依存関係の読み取りから | 65,058 → 65,058 | 63,142 → 63,142 |
| `Modules::types_at` | 93,218 → 44,942 | 113,718 → 51,793 |
| うち `Driver::expect_in` から | 44,719 → 15,552 | 50,725 → 17,554 |
| うち `annotate_scoped` から | 12,661 → 2,803 | 11,757 → 2,602 |
| うち列の `annotation` から | 11,547 → 3,880 | 27,182 → 9,068 |
| `Modules::local` から `qualified` へ | 19,555 → 0 | 18,024 → 0 |

[実行命令数](profile.jsonl)は `callgrind_annotate` の Ir。各関数は再帰番号なしの行で呼び出し先も含むため、
行どうしを合計できない。PDF 作成全体はプロセス全体の値で、後述のコンパイル時間とは範囲が異なる。

| 原稿 | 対象 | 旧版 | 初版 | 最終版 | 旧版比 |
| --- | --- | ---: | ---: | ---: | ---: |
| 花とグラフ | `Walk::next` | 28,542,380 | 9,983,877 | 9,983,881 | -65.02% |
| 花とグラフ | `Driver::check_local_written_type_names` | 11,934,608 | 921,453 | 921,453 | -92.28% |
| 花とグラフ | `Driver::require_binding_arrows` | 10,470,577 | 314,127 | 311,931 | -97.02% |
| 花とグラフ | `Modules::types_at` | 18,150,280 | 18,147,455 | 9,015,409 | -50.33% |
| 花とグラフ | `Modules::local` | 14,796,256 | 14,799,818 | 6,629,507 | -55.19% |
| 花とグラフ | `Driver::solve_with` | 409,414,111 | 410,160,691 | 405,300,073 | -1.00% |
| 花とグラフ | `Prelude::compile_body` | 1,107,934,715 | 1,087,453,009 | 1,069,665,688 | -3.45% |
| 花とグラフ | PDF 作成全体 | 1,408,577,745 | 1,387,684,326 | 1,370,009,175 | -2.74% |
| 格子路 | `Walk::next` | 27,588,193 | 9,722,771 | 9,722,652 | -64.76% |
| 格子路 | `Driver::check_local_written_type_names` | 11,479,863 | 836,530 | 836,572 | -92.71% |
| 格子路 | `Driver::require_binding_arrows` | 10,017,755 | 293,323 | 293,323 | -97.07% |
| 格子路 | `Modules::types_at` | 21,139,020 | 21,136,320 | 9,905,580 | -53.14% |
| 格子路 | `Modules::local` | 13,753,357 | 13,758,247 | 6,302,969 | -54.17% |
| 格子路 | `Driver::solve_with` | 411,412,226 | 411,906,815 | 407,634,925 | -0.92% |
| 格子路 | `Prelude::compile_body` | 1,215,161,998 | 1,195,772,815 | 1,176,731,746 | -3.16% |
| 格子路 | PDF 作成全体 | 1,736,089,713 | 1,714,142,353 | 1,695,163,293 | -2.36% |

## コンパイル中のメモリ

[各プロセスの記録](memory.jsonl)から、THP の設定ごとに 3 組の中央値と最小–最大を示す。一致した値は 1 個だけ記した。
原稿は標準環境の準備後からコンパイル結果を返すまで、編集は初回検査の後から編集結果を返すまでを計数した。
Rust のグローバルアロケータで確保と再確保を数え、累計要求量には再確保後のサイズを加えた。
ピークと終了時の増分は開始時の生存バイト数を引いた。最大 RSS は GNU time が記録したプロセス全体の値で、
計数範囲外の処理やアロケータが保持するページも含む。

### 既定設定

| 対象 | 計測値 | 旧版 | 新版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | 確保と再確保の回数 | 1,229,697 (1,229,634–1,229,860) | 1,225,223 (1,225,158–1,225,555) | -0.36% |
| 花とグラフ | 累計要求量 (B) | 208,328,556 (208,322,933–208,328,805) | 207,204,869 (207,201,616–207,208,790) | -0.54% |
| 花とグラフ | ピークの増分 (B) | 47,385,948 | 47,389,692 | +0.01% |
| 花とグラフ | 終了時の増分 (B) | 27,566,920 | 27,570,216 | +0.01% |
| 花とグラフ | 最大 RSS (KiB) | 88,016 (87,760–88,080) | 88,456 (87,952–89,704) | +0.50% |
| 格子路 | 確保と再確保の回数 | 1,355,933 (1,355,868–1,356,177) | 1,351,786 (1,351,771–1,351,792) | -0.31% |
| 格子路 | 累計要求量 (B) | 245,251,780 (245,248,243–245,253,711) | 244,171,934 (244,163,286–244,176,674) | -0.44% |
| 格子路 | ピークの増分 (B) | 60,512,052 | 60,515,444 | +0.01% |
| 格子路 | 終了時の増分 (B) | 36,366,511 | 36,369,439 | +0.01% |
| 格子路 | 最大 RSS (KiB) | 101,236 (100,008–101,408) | 98,860 (98,844–99,804) | -2.35% |
| 編集 | 確保と再確保の回数 | 2,739 | 2,740 | +0.04% |
| 編集 | 累計要求量 (B) | 699,071 | 699,087 | +0.00% |
| 編集 | ピークの増分 (B) | 377,108 | 377,108 | +0.00% |
| 編集 | 終了時の増分 (B) | 161,479 | 161,479 | +0.00% |
| 編集 | 最大 RSS (KiB) | 35,640 (35,536–35,856) | 35,768 (35,728–35,968) | +0.36% |

### mimalloc の巨大ページ利用を無効にした補足測定

| 対象 | 計測値 | 旧版 | 新版 | 変化率 |
| --- | --- | ---: | ---: | ---: |
| 花とグラフ | 確保と再確保の回数 | 1,229,706 (1,229,692–1,229,776) | 1,225,112 (1,225,080–1,225,422) | -0.37% |
| 花とグラフ | 累計要求量 (B) | 208,326,571 (208,324,000–208,330,809) | 207,202,651 (207,200,080–207,204,686) | -0.54% |
| 花とグラフ | ピークの増分 (B) | 47,385,948 | 47,389,692 | +0.01% |
| 花とグラフ | 終了時の増分 (B) | 27,566,920 | 27,570,216 | +0.01% |
| 花とグラフ | 最大 RSS (KiB) | 82,076 (82,004–82,156) | 82,484 (82,128–83,684) | +0.50% |
| 格子路 | 確保と再確保の回数 | 1,355,989 (1,355,975–1,356,024) | 1,351,765 (1,351,749–1,352,177) | -0.31% |
| 格子路 | 累計要求量 (B) | 245,258,035 (245,252,084–245,261,181) | 244,165,463 (244,160,953–244,170,393) | -0.45% |
| 格子路 | ピークの増分 (B) | 60,512,052 | 60,515,444 | +0.01% |
| 格子路 | 終了時の増分 (B) | 36,366,511 | 36,369,439 | +0.01% |
| 格子路 | 最大 RSS (KiB) | 96,908 (94,800–97,148) | 94,968 (94,724–96,076) | -2.00% |
| 編集 | 確保と再確保の回数 | 2,739 | 2,740 | +0.04% |
| 編集 | 累計要求量 (B) | 699,071 | 699,087 | +0.00% |
| 編集 | ピークの増分 (B) | 377,108 | 377,108 | +0.00% |
| 編集 | 終了時の増分 (B) | 161,479 | 161,479 | +0.00% |
| 編集 | 最大 RSS (KiB) | 22,528 (22,528–22,812) | 22,492 (22,396–22,728) | -0.16% |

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
| 既定 | 花とグラフ | 200.445 (161.625–265.796) | 181.533 (164.669–225.015) | -9.44% | -18.912 | 5/6 |
| 既定 | 花とグラフ ユーザー CPU | 178.950 (161.469–192.054) | 165.707 (160.769–196.694) | -7.40% | -5.418 | 5/6 |
| 既定 | 花とグラフ システム CPU | 14.088 (0.000–88.842) | 4.037 (0.000–59.203) | -71.34% | -7.902 | 3/6 |
| 既定 | 格子路 | 219.734 (159.793–528.848) | 180.613 (166.942–260.784) | -17.80% | -47.331 | 4/6 |
| 既定 | 格子路 ユーザー CPU | 174.173 (159.601–184.644) | 173.055 (159.104–187.898) | -0.64% | +0.157 | 3/6 |
| 既定 | 格子路 システム CPU | 45.525 (0.000–343.966) | 1.976 (0.000–88.444) | -95.66% | -43.549 | 4/6 |
| 既定 | 編集 | 0.398 (0.380–0.421) | 0.464 (0.367–0.532) | +16.49% | +0.054 | 1/6 |
| 既定 | 編集前の初回検査 | 10.151 (9.644–10.563) | 10.504 (9.733–11.589) | +3.47% | +0.647 | 2/6 |
| 無効 | 花とグラフ | 170.724 (158.159–184.247) | 168.730 (162.356–187.167) | -1.17% | +3.142 | 3/6 |
| 無効 | 花とグラフ ユーザー CPU | 161.720 (153.520–168.183) | 161.912 (140.605–171.918) | +0.12% | -1.258 | 3/6 |
| 無効 | 花とグラフ システム CPU | 11.867 (0.000–16.298) | 7.887 (0.000–43.420) | -33.54% | -0.262 | 3/6 |
| 無効 | 格子路 | 181.600 (163.995–188.160) | 181.032 (168.840–197.437) | -0.31% | +1.492 | 3/6 |
| 無効 | 格子路 ユーザー CPU | 173.765 (163.958–184.121) | 167.395 (162.699–183.445) | -3.67% | -5.684 | 4/6 |
| 無効 | 格子路 システム CPU | 4.024 (0.003–15.941) | 11.873 (0.000–19.698) | +195.07% | +7.834 | 1/6 |
| 無効 | 編集 | 0.434 (0.429–0.573) | 0.473 (0.390–0.525) | +9.01% | +0.005 | 3/6 |
| 無効 | 編集前の初回検査 | 10.379 (9.861–11.465) | 10.375 (9.946–10.741) | -0.04% | -0.029 | 3/6 |

### 編集の追加計測を含む集計

上の表は各設定の初回 6 組（`trial=1`）。編集のばらつきを調べるため、各設定で同じ手順を 4 系列追加し、
設定の順も交互にした。下の表は各設定で全 5 系列、30 組を含む。単位は ms。

| THP | 処理 | 旧版 | 新版 | 変化率 | 組の差 | 短縮 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 既定 | 編集 | 0.398 (0.314–0.605) | 0.416 (0.305–0.551) | +4.58% | +0.016 | 12/30 |
| 既定 | 編集前の初回検査 | 9.812 (9.173–11.173) | 9.992 (8.992–11.589) | +1.84% | +0.089 | 13/30 |
| 無効 | 編集 | 0.437 (0.333–0.593) | 0.421 (0.347–0.636) | -3.52% | -0.007 | 15/30 |
| 無効 | 編集前の初回検査 | 10.443 (9.037–14.471) | 10.279 (9.317–14.094) | -1.57% | -0.336 | 18/30 |

## 比較条件

基準は `ae7c1ac049`。初版は `3bc4f44300`、最終版の計測は `98ad29b2e1` の
`crates/yu-core/src` の実装を使った。計測開始後に追加したテストは release 版に含まれない。
計測版で未使用の警告が出た `console_value` は、呼び出し元がテスト専用のため、
公開時に同じ `#[cfg(test)]` を付けた。
公開用の基点は `ae7c1ac049`、コード変更の最後は `f428f1885b`。この変更後の実時間は再計測していない。
実時間とメモリは CPU 8 に固定した。
開始前に CPU 8 と 9 の負荷が 4 秒連続で各 15% 以下であり、全体の負荷が 5.2 コアを下回ることを確認した。

命令計測、時間計測、確保計数を分け、原稿と編集の結果を版ごとに別プロセスで比較するため、了承済みの拡張枠内で
155 起動、計時 600 秒を上限とした。実績は 139 起動（Callgrind 6、Python 5、時間計測の子 56、メモリ計測の子 36 と GNU time 36）、計時合計 118.213 秒。
ビルド、正しさの検査、負荷待ち、集計は含めない。計測データには時間の系列番号 `trial=1..5`、メモリの組番号 `sample=1..3` と
THP の設定（`default` または `off`）を付けた。

## 回帰検査

計測用の 3 版で、143 入力の構文木イベント 350,412 件、診断 87 件、回復 64 件を含む出力がバイト単位で一致し、
位置のテスト 3 件も成功した。型や診断範囲を含む 8 ケース、連続編集の受理と棄却各 192 件、
編集後の実行結果、両原稿のコンパイル結果、HTML、PDF が一致した。
`tools/census/yumark_graphics.py` で小数の座標、スコープ、ラベル、更新と回復を検査した。

公開用の作業ツリーで、下記の単体テスト 457 件、`script_rows` 1,107 件、
その他の結合テスト 39 組 1,071 件に成功した。合計 2,635 件成功、失敗 0 件、無視 15 件。
書式、依存関係、ワークスペースおよび既定機能を外した `yu-core` のチェックに成功した。
公開用のワークスペースの検査では `typeset/tex_symbols.rs` の `letter`、計測用の `math_pdf` のビルドでは
`scene/array.rs` と `scene/graphic.rs` に未使用の警告が出た。いずれも変更対象外。
ワークスペース全体のテストと Lean のビルドは実施していない。

- [局所的な注釈の照合](signatures.rs)では、関数とラムダの 2 形、直前の宣言 3 通り、局所束縛 8 形、
  型名 2 通り、後続の誤りの有無を組み合わせた。3 版で受理した 48 例の型、棄却した 144 例の診断と
  範囲が一致した。局所の未知名が 96 例、後続の未知名が 48 例だった。
- 二つの注釈の間の整数を長くしてから短くし、各版の位置を再解析と照合した。部分木を読み飛ばす場合、
  根の開始位置が 0 以外の場合、索引のない場合を含め、Rowan の先行順と照合した。
- 別ファイルの未使用の関数に局所的な型名の誤りを二つ置き、最初の診断の種類とファイル、範囲を確認した。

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
以下では空のビルド先から作る。比較用ツールは 3 版を Rowan にリンクする。
実行後は作業用の差分だけを外し、各作業ツリーを `git worktree remove` で取り外せる。

```bash
set -eu -o pipefail
ulimit -s 65536
d=$(realpath notes/verification/2026-12-28-expression-walks)
n=notes/verification/2026-12-27-rowan-comparison
w=$(mktemp -d)
export YULANG_CACHE=off YUMARK_FONTS="$w/fonts"
mkdir "$w/fonts"
for f in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
  ln -s "$(kpsewhich "$f")" "$w/fonts/$f"
done
sed '/then tree=yu_index_tree; fi/d' "$n/link.sh" > "$w/link.sh"
git worktree add --detach "$w/before" ae7c1ac049
git worktree add --detach "$w/first" ae7c1ac049
git worktree add --detach "$w/after" ae7c1ac049
git diff --binary ae7c1ac049 3bc4f44300 -- crates/yu-core/src | git -C "$w/first" apply
git diff --binary ae7c1ac049 98ad29b2e1 -- crates/yu-core/src | git -C "$w/after" apply
cd "$w/before"
for version in before first after; do
  (cd "$w/$version" && CARGO_TARGET_DIR="$w/target-$version" cargo build -j 5 \
    --release --locked -p yu-core --features syntax,pdf --example math_pdf)
  bash "$w/link.sh" "$w" "$version"
  dir="$w/target-$version/release/build"
  dep=()
  for folder in "$dir"/*/*/out; do dep+=(-L "dependency=$folder"); done
  rustc --edition 2024 -C opt-level=3 "$d/signatures.rs" "${dep[@]}" \
    --extern "yu_core=$(find "$dir" -name 'libyu_core-*.rlib' -print -quit)" -o "$w/signatures-$version"
  "$w/signatures-$version" > "$w/$version.signatures"
  cmp "$w/before.signatures" "$w/$version.signatures"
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
        for name in ("Walk>::next", "Driver>::check_local_written_type_names",
                     "Driver>::require_binding_arrows", "Modules>::types_at", "Modules>::local",
                     "Driver>::solve_with", "Prelude>::compile_body", "PROGRAM TOTALS"):
            prefix = {"Modules": "script::text::", "Walk": "dependencies::walk::", "Driver": "script::"}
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
cat > "$w/repeat.py" <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, "notes/verification/2026-12-27-rowan-comparison")
from compare import compare

with TemporaryDirectory() as tmp:
    for trial in range(4):
        for mode in (("off", "default") if trial % 2 else ("default", "off")):
            for reverse in (False, True):
                compare(Path(sys.argv[1]), Path(tmp), "edit", reverse, mode)
PY
wait_for_cpu
time timeout 90 taskset -c 8 python3 -B "$w/repeat.py" "$w" > "$w/repeat.jsonl"
python3 -B - "$w" <<'RESULTS'
import json, sys
from pathlib import Path
w = Path(sys.argv[1])
def rows(name):
    return list(map(json.loads, (w / (name + ".jsonl")).read_text().splitlines()))
def save(name, items):
    (w / (name + ".jsonl")).write_text("".join(json.dumps(r) + "\n" for r in items))
data = [dict(r, trial=1) for mode in ("default", "off") for r in rows(mode)]
data.extend(dict(r, trial=i//32 + 2) for i, r in enumerate(rows("repeat")))
save("times", data)
save("memory", [dict(r, sample=i//6 + 1, thp=mode)
                for name, mode in (("memory", "default"), ("off-memory", "off"))
                for i, r in enumerate(rows(name))])
RESULTS
cd - > /dev/null
git diff --binary ae7c1ac049 98ad29b2e1 -- crates/yu-core/src | git -C "$w/after" apply -R
git diff --binary ae7c1ac049 3bc4f44300 -- crates/yu-core/src | git -C "$w/first" apply -R
git worktree remove "$w/first"
git worktree remove "$w/after"
git worktree remove "$w/before"
```
