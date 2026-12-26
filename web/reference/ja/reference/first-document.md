# 灯台までの自転車旅

桟橋、入江、岬の灯台へと走った距離を、夕景のイラストを添えた1枚のPDFにまとめる。
3区間の距離から合計と棒グラフを作る。

<ProjectPreview />

## 1. `fold`で走行距離を足す

最初に桟橋まで4 km、そこから入江まで8 km、最後に灯台まで6 km走ったとする。
短い例は一つずつ`main.yu`に保存し、[`yulang run main.yu`](./cli.md)で実行する。
PDFを作る段階で、[Yumarkの組版用フォントとPDF出力に対応したCLI](./documents.md)が必要になる。

```yulang
my km = [4, 8, 6]
my total = km.fold 0: \sum n -> sum + n
say "%{total} km"
```

```text
18 km
```

[`fold`](./collections.md)は`sum`を0から始め、区間の距離`n`を一つずつ足す。
合計は4、12、18と変わる。
この最後の値をPDFの表題に入れる。

## 2. 距離から棒の右端を求める

棒の左端を同じ位置にそろえ、1 kmにつき1200ずつ右へ伸ばす。
左端の座標を22300にして、各区間の右端を計算する。

```yulang
my stops = ["桟橋", "入江", "岬"]
my km = [4, 8, 6]
for i in 0..2:
    my end = 22300 + 1200*km[i]
    say "%{stops[i]}  %{end}"
```

```text
桟橋  27100
入江  31900
岬  29500
```

`0..2`は0、1、2の順に値を渡す。
リストの先頭は0番目なので、`stops[i]`と`km[i]`で同じ区間の到着地と距離を取り出せる。
入江の棒の長さは31900から22300を引いた9600で、桟橋の棒のちょうど2倍になる。

## 3. `drawing`で夕景とグラフを描き、PDFにする

次の原稿を`report.yu`に保存する。
ダウンロードしたファイルにも同じ原稿が入っている。

`drawing`の左上が原点で、右に`x`、下に`y`が増える。
左側では空、太陽、海の順に色を重ねる。
海が太陽の下端を隠し、幅を少しずつ狭めた7本の長方形が水面の光になる。
右側では`fill`で棒を塗り、`text_at`でその両側に地名と距離を置く。

```yulang-fragment
use std::mark::format::*
use std::mark::slides::*
use std::mark::drawing::*

my stops = ["桟橋", "入江", "岬"]
my km = [4, 8, 6]
my total = km.fold 0: \sum n -> sum + n
my total_text = total.show

my navy = ink 19 54 72
my teal = ink 10 126 127
my coral = ink 234 85 54
my paper = ink 255 248 225

my chart = drawing 36000 14800:
    fill paper: rect(pt 0 0, pt 36000 14800)
    fill ink(255, 205, 139): rect(pt 0 0, pt 15000 9500)
    fill coral: circle(pt 5200 6750, 3500)
    for x in [2600, 4700]:
        draw: polyline [pt(x-700, 1800), pt(x, 2140), pt(x+700, 1800)]
    fill teal: rect(pt 0 8500, pt 15000 14800)
    for i in 0..6:
        my w = 3000 - 400*i
        my y = 8900 + 650*i
        fill paper: rect(pt(5200-w, y), pt(5200+w, y+150))
    fill navy: polygon [pt 3600 14800, pt 9900 9700,
                        pt 15000 8200, pt 15000 14800]
    fill paper: polygon [pt 10400 10000, pt 11000 5100,
                         pt 12400 5100, pt 13000 10000]
    fill coral: polygon [pt 10880 6080, pt 12520 6080,
                         pt 12700 7550, pt 10700 7550]
    fill navy: rect(pt 11450 8340, pt 11950 10000)
    fill navy: rect(pt 10700 3700, pt 12700 5300)
    fill paper: rect(pt 11100 4000, pt 12300 4900)
    fill navy: polygon [pt 10200 3700, pt 11700 2200, pt 13200 3700]

    for i in 0..2:
        my y = 3100 + 4300*i
        my end = 22300 + 1200*km[i]
        text_at(align="end", size=1550, ink=navy, pt(21400, y), stops[i])
        fill teal: rect(pt(22300, y-850), pt(end, y+850))
        text_at(align="start", size=1550, ink=navy, pt(end+600, y), km[i].show)

write_slides manuscript::get()

...

\slide[夕暮れの自転車旅　灯台まで \total_text; km]{
\chart;
}
```

`...`の後がYumarkの原稿で、`\slide[表題]{本文}`が横長の1ページになる。
`total.show`で合計を文字列に変え、`\total_text;`で表題に差し込む。
`\chart;`の位置には完成した図が入る。
`report.yu`を保存したディレクトリで次のコマンドを実行する。

```sh
yulang run report.yu -o report.pdf
```

`report.pdf`を開くと、表題に18 kmとあり、中央の入江の棒が最も長い。

## 4. 最後の区間で寄り道する

灯台へ向かう途中で3 km寄り道したとする。
`report.yu`の`my km = [4, 8, 6]`を`my km = [4, 8, 9]`に替え、別名で書き出す。

```sh
yulang run report.yu -o detour.pdf
```

2枚を見比べると、合計は21 kmになり、岬の棒だけが伸びて入江の棒を追い越す。
この図は3区間で、各区間が1〜9 kmの記録に合わせてある。
もっと長く走った日には、`1200`を小さくして右端の数字が図の中に収まるようにする。

別の題材を試すなら、[ギャラリー](./gallery.md)から作品を選ぶ。
