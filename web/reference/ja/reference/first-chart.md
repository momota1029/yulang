# 3つの部屋、12回の反響

スタジオ、ホール、吹き抜けで手をたたき、音の響きを午前と午後に2回ずつ測ったとする。
架空の12回の測定から、部屋ごとの平均と1回ごとのばらつきを1枚のPDFに描く。
点を囲む線を部屋別から時間帯別に引き直し、どちらの分け方で点がまとまるかを比べる。

<ProjectPreview />

## 1. 反響が戻るまでの時間を平均する

`echo`には、手をたたいてから反響が戻るまでの時間をミリ秒（ms）で並べた。
最初の4個がスタジオ、次の4個がホール、最後の4個が吹き抜けの記録である。
`main.yu`に保存し、[`yulang run main.yu`](./cli.md)で実行する。

```yulang
my echo = [24,28,32,36, 45,47,53,55, 64,68,72,76]
my mean i = (echo[i] + echo[i+1] + echo[i+2] + echo[i+3]) / 4.0
for start in [0, 4, 8]:
    say "%{mean start} ms"
```

```text
30.0 ms
50.0 ms
70.0 ms
```

`mean 4`は5番目の値から4個を取り出し、`(45 + 47 + 53 + 55) / 4.0`を計算する。
ホールの平均はほかの2部屋のちょうど中間にある。
ほかの測定項目を加えたときも、ホールの点はその中間に並ぶだろうか。

## 2. `assay_pca`で4項目から2本の軸を作る

**主成分分析**（PCA）は、複数の測定項目を組み合わせて、記録どうしの違いが大きく表れる軸を求める。
最初の軸を第1主成分（PC1）と呼ぶ。
次に、PC1と直交する方向のうち、ばらつきが最も大きい軸をPC2とする。

原稿の`values`は4行12列で、1列が1回の測定に対応する。
たとえば先頭の列`S1`は、スタジオでの午前の記録である。

| 行 | 測定項目 | `S1`の値 |
| --- | --- | --- |
| `Echo` | 反響の遅れ | 24 ms |
| `Decay` | 残響時間 | 0.6秒 |
| `Clarity` | 明瞭度 | 18 dB |
| `Level` | 音量 | 65 dB |

`assay_pca(scale=true, 0, data)`は最初の数値表を使う。
単位が異なるので、各行から平均を引き、標本標準偏差で割ってから軸を求める。
12回とも同じ値の行があると、標準偏差が0になるので標準化できない。

部屋と時間帯は点に色や形を付けるときに使う。
`labels`を作るとき、`i`を4で割った商が部屋を選び、2で割った余りが0なら午前、1なら午後とする。
別の表から記録を対応付ける方法は[測定IDと行列](./matrices.md)を参照。

## 3. `geom_encircle`で同じ部屋の点を囲む

[PDF出力に対応したCLIとYumarkのフォント](./documents.md)を用意する。
次の原稿を`rooms.yu`に保存するか、上のダウンロードを使う。
左の`card`には平均を棒で描き、右の`chart`には12回の測定を点で描く。

```yulang-fragment
use std::mark::format::*
use std::mark::typeset::*
use std::mark::slides::*
use std::mark::drawing::*
use std::mark::pcatools::*
use std::bioc::*
use std::bioc::pcatools::*

my names = ["スタジオ", "ホール", "吹き抜け"]
my ids = ["S1","S2","S3","S4","H1","H2","H3","H4","A1","A2","A3","A4"]
my echo = [24,28,32,36, 45,47,53,55, 64,68,72,76]
my values = [
    echo,
    [0.6,1.1,0.7,1.2, 1.5,2.0,1.3,2.1, 2.6,3.1,2.4,3.4],
    [18,16,19,16, 13,11,15,12, 7,8,10,6],
    [65,69,70,66, 74,78,79,73, 66,70,71,66]]
my fields = ["Echo","Decay","Clarity","Level"]
my labels = [["id","部屋","時間帯"]] + (0..11).map: \i ->
    my time = if builtin::int_mod(i,2) == 0: "午前" else: "午後"
    [ids[i], names[builtin::int_div(i,4)], time]

my data = (summarized fields ids values).annotate_samples labels
my fit = assay_pca(scale=true, 0, data)
my edge = geom_encircle(s_shape=0.35, expand=0.11)
my chart = fit.biplot_layer edge 1 (just 2) 0 1 0

my mean i = (echo[i] + echo[i+1] + echo[i+2] + echo[i+3]) / 4.0
my card = drawing 9800 15000:
    my white = ink 255 255 250
    my gold = ink 251 191 92
    fill ink(22, 54, 82): rect(pt 0 0, pt 9800 15000)
    text_at(ink=white, size=930, pt 4900 1500, "反響の遅れの平均")
    for i in 0..2:
        my y = 3950 + i*3850
        my ms = mean(4*i)
        text_at(size=900, ink=white, align="start", pt(950,y), names[i])
        text_at(size=900, ink=gold, align="end", pt(8850,y), "%{ms} ms")
        fill gold: rect(pt(950,y+850), pt(950+100*ms,y+1580))

my small(d: _ -> [typography] rows) = with_size(fragment d, 11)
write_slides manuscript::get()

...

\slide[3つの部屋、12回の反響]{
\place(x=32, y=92, width=180, height=275){\card;}

\place(x=235, y=92, width=448, height=275){\small{\chart;}}
}
```

`\place`で左右の図を置く場所を指定する。
右側は`\small{...}`で文字の大きさを11ポイントにすると、図も縮小されて枠に収まる。
`rooms.yu`を保存したディレクトリで次のコマンドを実行し、`rooms.pdf`を開く。

```sh
yulang run rooms.yu -o rooms.pdf
```

ホールの`H1`から`H4`は横軸の中央付近にあり、縦軸ではほかの2部屋よりも上に集まる。
軸に添えた71.9%と25.3%は、4項目を標準化した後の全分散のうち、各主成分が説明する割合である。
囲み線は同じ色の点をたどるための目印で、統計的な信頼領域を表すものではない。

## 4. `biplot_layer`で部屋別と時間帯別を比べる

`fit.biplot_layer edge 1 (just 2) 0 1 0`は、次の順で図の設定を受け取る。

| 引数 | 図に反映するもの |
| --- | --- |
| `edge` | `s_shape=0.35`で曲線の形を決め、`expand=0.11`で作図領域の短辺の11%を外側の余白にする |
| `1` | `labels`の列番号1（部屋）で点の色と囲み線を決める。列番号0はID |
| `just 2` | 列番号2（時間帯）で記号を決める。丸が午前、四角が午後 |
| `0 1` | 横軸にPC1、縦軸にPC2を使う。主成分の番号は0から始まる |
| 最後の`0` | 測定項目の重みを示す矢印を0本にする |

`my chart`の行で`1 (just 2)`を`2 (just 1)`に替え、別名で書き出す。

```sh
yulang run rooms.yu -o time.pdf
```

今度は午前と午後の囲み線がそれぞれ3部屋にまたがり、大きく重なる。
変えたのは色と記号に使う列なので、各点の主成分の値も、軸に添えた割合も変わらない。
この12回の記録では、時間帯よりも部屋で分けた方が点がまとまる。

[3つの主成分を比べる作例](https://github.com/momota1029/yulang/blob/main/examples/yumark_statistics/pcatools_profile.yu)では、18回の測定を使い、縦軸だけを替えて同じ記録を比べる。
別の題材は[ギャラリー](./gallery.md)から選べる。
