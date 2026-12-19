# 二段組みの測量ノート

[岸までの距離から干潟の面積を求める](main.yu)では、8 m間隔で測った六つの距離から、
岸の形を描き、五つの台形の面積を表にまとめる。数値は作例用の仮想データである。

`std::mark::journal` の `write_journal` は、表題・著者名・概要を全幅で組み、本文を
二段で組む。片段は20字分、段間は2字分である。本文に置いた `\wide_figure` と
`\wide_table` は表題と一緒に左右の段をまたぐ。図の前の脚注は、呼び出した段の下、
図のすぐ上に置かれる。図と表題が収まらなければ、両方が次のページに移る。

## 測定値を変える

原稿の `offsets` に並ぶ六つの値のうち、五番目の `7` を `6` に変えて組み直してみよう。
図の32 m地点で岸が測線に1 m近づき、両隣の台形の面積がそれぞれ4 m²減る。
表の合計は200 m²から192 m²になる。末尾では `check_area` が両端の測定値だけを
半分にして、同じ面積を求める。

## PDF と HTML を出力する

リポジトリのルートで次のコマンドを実行する。標準書体は Latin Modern Math と
原ノ味明朝・原ノ味角ゴシックを使う。自動で見つからない場合は、三つの書体を置いた
ディレクトリを環境変数 `YUMARK_FONTS` に指定する。

```sh
cargo build --release -p yu-core --features syntax,pdf --example math_pdf
target/release/examples/math_pdf --flow examples/yumark_journal/main.yu survey.pdf
target/release/examples/math_pdf --html examples/yumark_journal/main.yu survey.html
```

HTML では段を設けず、本文中の同じ位置に SVG の図と HTML の表を置く。
本文の「図1.1」と「表2.1」は、どちらの形式でも表題へのリンクになる。

## 配置の検査

Python 3.10 以降と `pypdf` がある環境では、次のコマンドで
[検査スクリプト](../../tools/census/yumark_spanning.py)を実行できる。

```sh
python3 tools/census/yumark_spanning.py target/release/examples/math_pdf
```

原稿の一時コピーを使って、出力の位置情報と参照先、測定値変更後の面積、図と表題が
次ページに移る場合、段幅に収まらない図表の診断を調べる。
