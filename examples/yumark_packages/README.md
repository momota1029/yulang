# Yumark の文書モジュールを選ぶ

[奇数を順に足す](notes/main.yu)は、一つの原稿で表、命題、証明、文献を組み合わせる。
[方眼紙の例](main.yu)と[その英語版](en/main.yu)は、複数の章で同じ設定を共有する。

## 既存の原稿を移す

親原稿で、本文や子の章が使うモジュールを開く。例えば次の原稿には表と証明がある。

```yu
use std::mark::format::*
use std::mark::article::*
use std::mark::ams::theorem::*
use std::mark::table::*

my cells(n: int) = [n.show, (n*n).show]
my squares() = table_rows ["整数", "平方"] cells [1, 2, 3]

write_article manuscript::get()

...

\table:values[整数と平方]{\squares()}

\proposition:odd{奇数の平方は奇数である。}

\proof{整数 $k$ に対して $(2 k + 1)^2 = 2 (2 k^2 + 2 k) + 1$ と書ける。}

\values;の最初と最後の行は\odd;の例である。
```

| 以前の入口 | 移行先 |
| --- | --- |
| `typeset` や `article` から暗黙に使えた定理と証明、`use std::mark::theorem::*` または `use std::mark::*` | `use std::mark::ams::theorem::*` を明示する |
| `use std::mark::jlreq::{*, table}` | `use std::mark::table::*` を追加し、和文の版面には `use std::mark::jlreq::*` を残す |
| `jlreq` から表と図の両方を取り込む原稿 | 表は `table` に分け、図は `use std::mark::jlreq::{*, figure}` で開く |
| `typeset` の `grid`、`tabular` | `use std::mark::table::*` |
| `typeset` の `bib`、`bibliography`、`references` など | `use std::mark::bibliography::*` |
| 著者が `labelled` を呼んで環境を定義する原稿 | `use std::mark::*` を明示する。例は[奇数の平方](../yumark_references/main.yu) |
| `std::yumark::format`、`std::yumark::typeset`、`std::yumark::article` | `std::mark` 配下の同名モジュールにそろえる |

文字色や段落の指定などを自分で行う場合は `use std::mark::typeset::*` も残す。
`typeset` の `figure` は名前と題を文字列で受け取る。角括弧で題を書く場合に
`jlreq::{*, figure}` と明示すると、同名の関数のうち `jlreq` の方を使える。

## 表のもとになるデータ

`table_rows 見出し 変換 データ` は、データを一件ずつ文字列の行に変換し、先頭に見出し行を置く。
変換結果は見出しと同じ列数にする。[改ページの例](../yumark_article/method.yu)では、
各ページの行数と費用を持つレコードから一行を作っている。

`table_columns 列のリスト` は同じ長さの文字列の列を横に並べる。各列の先頭に見出しを置く。
[方眼紙の例の表](method.yu)では、東、北、道のり、直線距離の四列を渡す。
空の表、空の列、長さの違う列は診断する。既に行ごとに並んだデータには `grid` も使える。

## 命題と系

`\proposition:名前{本文}` と `\corollary:名前{本文}` は、定理、補題、定義と同じ番号列を使う。
本文からは `\名前;` で参照できる。文字列のキーを使う場合は
`\proposition_ref("名前")` と `\corollary_ref("名前")` で参照先の種類も指定できる。
証明の最後が別行数式や図表なら、次の行の右端に証明完了記号を置く。

## 複数の文献ファイル

[奇数の例](notes/main.yu)では、見本用の [BibTeX](notes/algebra.bib) と
[TOML](notes/data.toml) をこの順に読み、本文では逆順に引用する。

```yu
my papers = read_many english_reference ["algebra.bib", "data.toml"]
my sources = ["sums", "difference"]
```

本文で `\cite_many(sources)` と書くと、各番号に別々のリンクが付く。
末尾に `\bibliography(papers)` を置けば、初出順に文献が並ぶ。
ファイルをまたいで同じキーを複数回登録すると、単一ファイルのときと同じく診断する。

`english_reference` は著者、年、題、掲載誌などを英文向けに組み立てる。
DOI があれば DOI を使い、なければ URL を使う。独自の書式関数も渡せる。
入力項目と単一ファイルの読み方は[書誌データの例](../yumark_sources/README.md)を参照。

## 実行と検査

リポジトリのルートで、標準書体を使える環境から次のように実行する。

```sh
yulang examples/yumark_packages/notes/main.yu -o notes.pdf
math_pdf --html examples/yumark_packages/notes/main.yu notes.html
cargo test -p yu-core --features syntax --test yumark_chapters mark:: -- --test-threads=2
```

出力には表 1、命題 1、系 2 と証明完了記号が二つ現れる。文献一覧は
「Sums of the first five odd numbers」が先、「Differences of squares」が後になる。
