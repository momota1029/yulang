# 和文の版面の検算

2026-12-18。同じ[原稿](paper.yum)を [一段](single.yu)と[二段](double.yu)で組む。
用紙は A4、本文は原ノ味明朝 10 pt、行送りは 17 pt。1 pt は 1/72 インチ。
[表題・要旨・見出しの組み方](article.yu)と[版面の計算](frame.yu)は Yulang で書いた。

## 出力する

リポジトリのルートで実行する。検算には Python 3 と pypdf、MuPDF の `mutool`、
TeX Live の `kpsewhich`、原ノ味明朝・ゴシック、STIX Two Math が要る。
`--jlreq` を付ける場合は LuaLaTeX と jlreq も使う。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --example math_pdf
bin="${CARGO_TARGET_DIR:-target}/release/examples/math_pdf"
out=target/yumark-article
python3 -B tools/census/yumark_article.py "$bin" --out "$out" --jlreq
```

`single.pdf` と `double.pdf` に加えて、実行した `.yu`、原稿と紙面を結ぶ `.json`、ブラウザ用の
`.html` が同じディレクトリに残る。見本だけを出す場合は次のように組み立てる。
`style=double` に変えても原稿は同じファイルを使う。

```sh
a=notes/verification/yumark-article
style=single
mkdir -p "$out"
{
    sed '/^emit (output()) 0/,$d' notes/verification/yumark-math-script.yu
    cat "$a/frame.yu" "$a/$style.yu" "$a/article.yu" "$a/paper.yum"
} > "$out/$style.yu"
"$bin" --map --flow "$out/$style.yu" "$out/$style.pdf" \
    '𝑎𝑏𝑐𝑑𝑒𝑓𝑔ℎ𝑖𝑗𝑘𝑙𝑚𝑛𝑜𝑝𝑞𝑟𝑠𝑡𝑢𝑣𝑤𝑥𝑦𝑧+−=0123456789√()×,⋅≤≥→∑∫C' \
    "$(kpsewhich STIXTwoMath-Regular.otf)" "$(kpsewhich HaranoAjiMincho-Regular.otf)" \
    --body "$(kpsewhich HaranoAjiGothic-Medium.otf)" > "$out/$style.json"
"$bin" --html "$out/$style.yu" "$out/$style.html"
```

## 版面を変える

`a4 {} 42 1` は一段 42 字、`a4 {} 22 2` は各段 22 字で段間 20 pt の二段になる。
`stock layout {}` は上下左右中央に置く。次の設定ではのど 70 pt、天 60 pt を固定する。
`trim_open:false` は行頭の開き括弧を全角のままにする指定である。

```yulang
my layout = a4 {em:10,leading:17,lines:38,ascent:880,trim_open:false} 42 1
my page = stock layout {inner:70,top:60}
```

本文の字号、行送り、段間は整数 pt、基線より上の割合は千分率で指定する。
`article_grid` を直接作れば用紙の幅と高さも変えられる。行送りは本文の字号に
行間の最小の空き 2 pt を足した値以上を指定する。冒頭の全幅の要素の後に
`\begin_body()` を一度置く。段組みの開始と紙面の設定をここでまとめて渡す。
一段版の字下げは本文だけに適用し、別行式の中心と式番号の右端は動かさない。

## PDF での照合

比較には LuaHBTeX 1.22.0、jlreq 2025/3/16 と MuPDF 1.27.0 を使用した。
[クラスの版面指定](https://github.com/abenori/jlreq/blob/master/README-ja.md)に合わせ、
LuaLaTeX 側は `jafontsize=10bp`、`baselineskip=17bp`、`number_of_lines=38` とした。
二段では `line_length=22zw`、`column_gap=20bp` を指定した。
比較原稿は「春」を各段の字数分ずつ並べた 38 行。`mutool draw -F stext` で
全字の原点を読み、各軸の絶対差を 0.002 pt 未満とする。数値は左上基準の pt。

| 構成 | 版面の幅 × 高さ | 左段または一段の開始位置 | 右段の開始位置 | 先頭と末尾の基線 | 字数 | 最大差 |
|---|---:|---:|---:|---:|---:|---:|
| 一段 | 420 × 639 | 87.638 | — | 110.245、739.245 | 1,596 | 0.000210 |
| 二段 | 460 × 639 | 67.638 | 307.638 | 110.245、739.245 | 1,672 | 0.000230 |

- `春A風` と `春$x$風` は両方とも「春」の原点から 12.5 pt で欧字・数式が始まる。
  欧字と数式の書体はそろえていない。「風」の開始位置は順に Yumark が 109.818、108.228、
  jlreq が 110.138、108.353 だった。和文以外の字幅の一致までは要求しない。
- `「春」、風` は行頭の `「` の原点が 82.638 pt、「春」が 92.638 pt。
  `」` と `、` の間も半字詰まる。4 字幅では一行、行頭を全角に戻すと二行になる。
  一行分の「春」に読点を続けた例と、41 字の後に `「風」` を続けた例では、
  両処理系で行頭の読点と行末の開き括弧を避け、同じ位置で折れた。
- Yumark 側では、分数を一つ含む 38 行が二ページになり、末尾の二行段落が分離しない。
  基線より上を 75 % にした「春」は上だけ 8.43 pt に広がる。既定の `g` は下だけ 2.6 pt に広がる。
  番号 2 開始の見開きでは、のどが右、左の順に入れ替わる。

検算は[実行スクリプト](../../../tools/census/yumark_article.py)と
[版面の補題](../../../lean/Yulang/ArticleFrame.lean)に分けた。
論文全体の改行・改ページやフォント処理を jlreq と同一にすることは検査の対象外である。
