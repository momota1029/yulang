# 章見出しと別行立ての数式を含む原稿の編集

[測定計画](plan.md)と[比較に使う版](versions.sh)。163 段落、4 ページの同一原稿から始め、
変更を一つずつ加えた。節の追加、数式の追加ともに二つの CPU で全 24 組の実時間が縮んだ。
[周回をそろえた比](paired.txt)の中央値はそれぞれ 6.06・5.76 倍、5.57・4.33 倍。
一方、本文を 1 段落追加する編集では同じ比が 0.95・0.93 倍となった。

## 再利用の条件

CLI の保存用に、リンク済みの標準の紙面、数式の実装、外部の原稿を含まない入力を対象にした。
スコープを導入しない複数ブロックの本文で、各固定ブロックの前後に置けるものを
通常の段落、定数の別行数式、投影を検査できたリテラルの見出しに広げた。
[入力列](../../../crates/yu-core/src/effect/nominal/syntax/script/document/rows.rs)から
本文、原稿位置、種別または見出しの深さを表す `#` の列、参照用の名前を読む。
描画時は通常の見出し関数に深さと名前と本文を渡し、元の順序でブロックを追加する。
解決した関数が標準の宣言に由来し、引数がすべて正格であることを検査する。
イベント、型、式、計算を含む見出しなどの固定部分は引き続き照合する。
見出しがあるかどうかは描画コードの形に影響する。最初の見出しの追加と最後の削除では
作り直す。最初と最後の数式で構文上の機能が変わるときは両版を再リンクし、
実際の依存を調べる。再利用できない場合は通常のコンパイルを使う。

[追加の 21 例](variants.csv)では各入力ごとに保存ありと無効の終了状態、標準出力、
標準エラー、PDF 全バイトを照合した。14 例で保存ファイルを維持し、
見出しと参照の同時追加、文中の数式の追加、見出しの有無の切り替え、
前置きの変更の 5 例で更新した。残る 2 例は未定義の式で、同じ診断を返した。
[回帰テスト](../../../crates/yu-core/tests/cli_cps/cache.rs)も参照。

## 所要時間

Core i7-12700、Linux、release の `syntax,pdf`。各列はプロセス起動から PDF の出力完了までの
実時間の中央値、単位 ms。1 周の予熱後に各 12 周。変更前後を交互に先行させ、
各周で編集の順番を変えた。保存先は各周空にし、異なる編集の間に最初の保存内容に戻した。
Typst 0.15.1 と pdfTeX 1.40.28 は同等の文面を毎回新しいプロセスで処理した。
紙面設計、改行やフォントは各処理系のもの。各 PDF の本文順と編集内容は `pdftotext` で検査し、
Yuami の PDF はキャッシュを無効にした出力とも照合した。照合時間は含まない。

| 操作 | CPU 8 前 | 後 | Typst | pdfLaTeX | CPU 12 前 | 後 | Typst | pdfLaTeX |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 保存無効 | 933 | 991 | — | — | 609 | 754 | — | — |
| 初回保存 | 1077 | 977 | — | — | 666 | 717 | — | — |
| 同じ原稿 | 193 | 178 | 163 | 530 | 90 | 102 | 138 | 431 |
| 見出しの文言変更 | 828 | 158 | 172 | 530 | 621 | 121 | 140 | 446 |
| 節を追加 | 950 | 142 | 170 | 559 | 675 | 112 | 136 | 434 |
| 数式を追加 | 949 | 175 | 170 | 511 | 667 | 152 | 132 | 446 |
| 見出し、数式 2 個、本文を追加 | 1121 | 162 | 178 | 527 | 646 | 164 | 142 | 450 |
| 本文を追加 | 127 | 173 | 174 | 517 | 103 | 121 | 135 | 432 |
| 16 段落を削除 | 137 | 168 | 159 | 511 | 108 | 106 | 133 | 421 |

同時ビルドあり。[CPU 8 の全試行](final-pair.csv)と[集計](final-pair.txt)、
[CPU 12 の全試行](final-repeat.csv)と[集計](final-repeat.txt)には CPU 時間と範囲も残した。
初回の短縮は確認できない。同じ原稿と本文のみの編集では、周回ごとの比較においてどちらの CPU でも
変更後の方が遅い回が多い。[Callgrind](instructions.csv) の命令数は本文追加で
550,575,162 → 557,642,916、同じ原稿で 544,814,407 → 550,463,545、保存無効で
1,830,758,434 → 1,833,386,810。命令数と実時間では増分の比が異なる。
保存ファイルは 1,697,567 → 1,701,011 バイト。

## 再現

[前回の比較後のソース](../2026-12-30-everyday-release/versions.sh)を固定し、今回の
`crates/yu-core/src` の変更だけを適用した。並行作業に由来する型検査と標準ライブラリの差を除く。
ルートで次を実行する。Python 3、Cargo、Typst、pdfLaTeX、Poppler、Valgrind が必要になる。

```bash
set -eu
e=notes/verification/2026-12-30-article-edits
d=$(mktemp -d)
ulimit -s 65536
bash "$e/versions.sh" "$d/src"
for name in after print; do
  CARGO_TARGET_DIR="$d/$name" cargo build --manifest-path "$d/src/$name/Cargo.toml" \
    --release --locked -p yu-core --features syntax,pdf --bin yuami
done
a="$d/after/release/yuami"
b="$d/print/release/yuami"
for cpu in 8 12; do
  taskset -c "$cpu" python3 -B "$e/edit.py" "$d/t$cpu" "$a" "$b" 12 > "$d/t$cpu.csv"
  python3 -B "$e/edit.py" "$d/t$cpu.csv"
done
python3 -B "$e/paired.py" "$d/t8.csv" "$d/t12.csv"
taskset -c 6 python3 -B "$e/variants.py" "$b" "$d/check"
taskset -c 10 python3 -B "$e/count.py" "$d/profile" text,same,off before="$a" after="$b"
```

## 結合時の検査

`syntax,pdf` の `typeset`、`yumark_chapters`、`yumark_session` は
通常無視されるものも含め 120 件通過。ライブラリの関連テストは
760 件通過、14 件無視。`cli_cps` のキャッシュは通常版と JIT 版で各 12 件通過した。
並行して変更された標準ライブラリの参照解決と組み合わせ、JIT 版で
文書・エディター・モジュール 27 件、CLI 82 件、標準モジュールと参照注釈 205 件、
編集セッション 3 件を再検査した。`cargo fmt --check`、`cargo xtask check-graph`、
`cargo check --workspace` も実行した。
