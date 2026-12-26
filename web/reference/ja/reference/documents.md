# Yumarkで文書を組む

Yumarkは、Yulangの計算結果を本文や数式、図と一緒に組むための記法である。
一つの`.yu`ファイルに出力の手順と原稿を書き、HTMLやPDFを作れる。

[入門「灯台までの自転車旅」](./first-document.md)では、距離の合計と棒グラフを1枚のPDFにまとめる。
[「3つの部屋、12回の反響」](./first-chart.md)では、測定値の平均と散布図を横に並べる。

## `...`と`manuscript::get()`で原稿を読む

字下げせずに`...`だけを書いた行の後から、ファイルの末尾までが原稿になる。
`manuscript::get()`で原稿を取り出し、`.render`で選んだ形式に描画する。
次の例は`main.yu`に保存し、[`yulang run main.yu`](./cli.md)で実行できる。
HTMLを標準出力に書くので、組版用のフォントは要らない。

```yulang
use std::mark::format::*
use std::mark::html::*

my count n = (n * n).show
say: (html {tag:0,}).render manuscript::get()

...

点の数は\count(3)個。

2 < 3
```

```text
<p>点の数は9個。</p><p>2 &lt; 3</p>
```

本文の`\count(3)`が関数`count`を呼ぶ。
空行で分けた二つの段落はそれぞれ`<p>`で囲まれ、本文の`<`は`&lt;`になる。
`yulang run main.yu > note.html`と書けば、このHTMLをファイルに保存できる。

出力の手順は`...`より前に置く。
原稿を取得しただけでは何も出力されず、本文で再び`...`と書いてもコードには戻らない。
`---`は[文書コメント](./syntax.md)の区切りである。

## `'[ ]`と`'{ }`で文書に計算を埋め込む

`'[本文]`は行内の文書、`'{本文}`は複数の段落を含められるブロックの文書を作る。
どちらも**文書値**であり、描画先を引数に取る関数として使える。
埋め込んだ式は、文書値を作った後、描画するたびに評価する。

```yulang
use std::mark::format::*
use std::mark::html::*

my answer() =
    say "計算"
    (3 * 3).show
my label = '[答えは\answer()。]
my web = html {tag:0,}

say "準備完了"
say: label web
say: label web
```

```text
準備完了
計算
答えは9。
計算
答えは9。
```

`label web`を2回呼ぶので、`answer()`も2回動く。
計算を一度で済ませるには、文書を作る前に`my result = answer()`で値を求め、本文に`\result;`と書く。
`;`は後ろの文字を名前から切り離す。

`\f(x)`はYulangの引数、`\f[題]`は行内文書、`\f{本文}`はブロック文書を`f`に渡す。
`\f (x)`と空白を挟むと`(x)`が本文に残る。
引数の組み合わせは[Yumarkの仕様](https://github.com/momota1029/yulang/blob/main/spec/yumark.md)を参照。

## `write_article`で数式と`drawing`の図を組む

[ブラウザ版のYumark](https://yulang.momota.pw/yumark/)で`main.yu`の内容を次の原稿に置き換える。
手元でPDFを作る場合は、同じ内容を`dots.yu`に保存する。
`n`を3から4に変えると、本文の点の数が9から16に変わり、図も縦横4個ずつになる。

```yulang-fragment
use std::mark::format::*
use std::mark::article::*
use std::mark::drawing::*

my n = 3
my count = (n * n).show
my dots = drawing 8000 8000:
    for y in 0..<n:
        for x in 0..<n:
            fill ink(0, 105, 116): circle(pt(1000+2000*x, 1000+2000*y), 500)

write_article manuscript::get()

...

# 正方形に並べた点

一辺に $n$ 個ずつ並べると、全部で\count;個になる。

$$ N = n^2 $$

\dots;
```

`# 正方形に並べた点`の`#`は見出しの印である。
見出しの題名はプレーンテキストとして扱う。
本文中の`$n$`は文字としての数式で、変数の値は`\count;`のように埋め込む。
`$$ N = n^2 $$`は独立した行に組む。

`drawing`に幅、高さ、描画する処理を渡す。
図の左上が原点で、右に`x`、下に`y`が増える。
1000が本文の文字の大きさを表す1 emに相当するので、この図は縦横8 emである。
`\dots;`は空行で区切った段落に一つだけ置く。
同じ段落に句点を足すと行内に描く処理が必要になる。
曲線や矢印の描き方は[作図の例](https://github.com/momota1029/yulang/tree/main/examples/yumark_graphics)にある。

## プレビューと`yulang run -o`でPDFを作る

ブラウザーでは「紙面編集」をオンにすると、組み上がった紙面に直接書き込める。
「PDF」を選ぶと現在の原稿を書き出せる。

手元ではPDF出力に対応した`yulang`と組版用のフォントを使う。
ソースからビルドする場合は、リポジトリのルートで`cargo build --locked -p yu-core --features syntax,pdf --bin yulang`を実行し、`target/debug/yulang`を使う。
`dots.yu`を保存したディレクトリで、次のどちらかを実行する。

```sh
yulang run dots.yu
yulang run dots.yu -o paper.pdf
```

`write_article`は、1行目なら原稿の隣に`dots.pdf`を、2行目なら作業ディレクトリに`paper.pdf`を作る。
`--`の後に書いた`-o`はスクリプトの引数になる。

フォント同梱版の`yulang-with-fonts`では、`bin`と`share`を一緒に展開する。
自分で指定する場合は、次の3ファイルを置いたディレクトリを環境変数`YUMARK_FONTS`に設定する。

- `latinmodern-math.otf`
- `HaranoAjiMincho-Regular.otf`
- `HaranoAjiGothic-Medium.otf`

`YUMARK_FONTS`が未設定なら、インストール先の`share/yulang/fonts`を探し、足りないファイルは`kpsewhich`で探す。
`PDF support is unavailable`と表示された場合は、PDF出力に対応した版が必要になる。

## 研究ノート、LaTeX、スライドの出力を選ぶ

出力する形式は原稿で呼ぶ関数が決める。
`write_article`のまま`-o paper.tex`を指定しても、LaTeXには切り替わらない。

| 目的 | `std::mark::format::*`と一緒に読み込むモジュール | 出力の呼び出し |
| --- | --- | --- |
| [研究ノート](https://github.com/momota1029/yulang/blob/main/examples/yumark_notes/quickstart.yu) | `std::mark::notes::*` | `write_notes {} manuscript::get()` |
| [編集できるLaTeX](https://github.com/momota1029/yulang/blob/main/examples/yumark_latex/main.yu) | `std::mark::latex::*` | `write_latex manuscript::get()` |
| [発表スライド](https://github.com/momota1029/yulang/blob/main/examples/yumark_slides/main.yu) | `std::mark::slides::*` | `write_presentation manuscript::get()` |

スライドでは`\slide[題]{本文}`一つが1枚に対応する。
`write_presentation`は出力先の拡張子で形式を選ぶ。
`.pdf`はPDF、`.pptx`はPowerPoint、`.tex`はLaTeXのBeamerになる。
紙面に時間や音声を加える方法は[動画](./video.md)を参照。
