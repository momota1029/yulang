# 月夜の湖を飛ぶ蛍

月が映る湖の上を、蛍が横向きの8の字を描いて飛ぶ。
3秒の無音動画をYumarkで作り、式を一つ替えて飛び方を変えてみよう。

<ProjectPreview />

## 3秒を90フレームに分ける

毎秒30フレームで3秒間飛ばすには、蛍の位置を90個決めればよい。
位置を変えるタイミングを`\rhythm`に伝えるため、1フレームに一つずつ`x`を並べよう。
次の例を`timing.yu`に保存し、[`yulang run timing.yu`](./cli.md)で文字数と角度を確かめる。

```yulang
my frames = 0..<90
my ticks = frames.map: \i -> "x"
say: (ticks.join "").len
say: [0, 1, 45, 89].map: \i -> 4.0 * i
```

```text
90
[0.0, 4.0, 180.0, 356.0]
```

[範囲と`map`](./collections.md)を使うと、`0..<90`の各番号を`"x"`に変換できる。
つないだ文字列は90文字になった。
蛍が1周する間に角度を4度ずつ進めると、最後のフレームは356度になる。
あと4度進めば最初の位置に戻る。

## `scene.yu`に風景と飛び方を書く

ページ上部から`scene.yu`をダウンロードするか、次の原稿を同じ名前で保存する。
背景を描くのは`lake`、蛍が通る点の列を作るのは`flight`だ。
先に`flight`と、末尾の`\hop`を見比べてみよう。

```yulang-fragment
use std::mark::movie::*
use std::mark::drawing::*

my gold = ink 255 201 70
my cream = ink 255 249 190
my pine = ink 10 20 51
my frames = 0..<90
my ticks = frames.map: \i -> "x"
my flight delay = frames.map: \i ->
    my angle = 4.0 * i - delay
    pt(31000 + 20400*sin_deg(angle), 22600 - 4400*sin_deg(2*angle))

my tree x h =
    for j in 0..3:
        my w = h * (0.09 + 0.04*j)
        my y = 34000 - h + j*h*0.19
        fill pine: polygon [pt(x,y), pt(x-w,y+h*0.43), pt(x+w,y+h*0.43)]

my lake() = drawing 62000 34000:
    for i in 0..24:
        fill (ink(20+5*i, 26+3*i, 80+4*i)): rect(pt(0,i*800),pt(62000,i*800+850))
    for i in 1..57:
        my s = pt(31000 + 30200*sin_deg(137*i), 6600 + 6000*cos_deg(55*i))
        fill cream: circle(s,95+60*cos_deg(42*i))
    my moon = pt 42600 10900
    fill (ink 224 143 156): circle(moon,7900)
    fill (ink 255 184 131): circle(moon,7000)
    fill (ink 255 230 165): circle(moon,6000)
    fill (ink 87 71 158): polygon [pt(0,14500),pt(13900,8800),pt(26800,16000),
        pt(36600,12200),pt(48700,16900),pt(62000,10100),pt(62000,21000),pt(0,21000)]
    fill (ink 39 44 112): polygon [pt(0,10200),pt(17500,16700),pt(25900,13300),
        pt(40200,19600),pt(57600,12400),pt(62000,13000),pt(62000,21300),pt(0,21300)]
    for i in 0..17:
        my y = 19800 + i*780
        fill (ink(46-2*i, 121-5*i, 164-5*i)): rect(pt(0,y),pt(62000,y+850))
        my glint = pt(42600 + 1200*sin_deg(130*i), y+180)
        fill (ink 255 188 122): ellipse(glint, 4100-185*i, 105)
    fill pine: polygon [pt(0,26700),pt(17400,34000),pt(0,34000)]
    fill pine: polygon [pt(62000,28100),pt(47400,34000),pt(62000,34000)]
    tree 5200 23800
    tree 10000 10600
    tree 12800 5800
    tree 57600 18400
    tree 53500 12000
    tree 50400 5900

write_movie(bpm=120, hosts=false, manuscript::get())

...

\scene{
    \lake()
}

\cover()

\hop(ink=gold,radius=3,flight 16)

\hop(ink=gold,radius=5,flight 8)

\hop(ink=gold,radius=10,flight 0)

\hop(ink=cream,radius=6,flight 0)

\rhythm(division=15,ticks.join "")
```

`lake`では、空と湖を少しずつ色の違う長方形で塗り、細い楕円を重ねて月の光を描く。
`\scene`に置いたこの背景を`\cover()`で画面いっぱいに広げる。

`\hop`は、指定した点の列に沿って光の粒を動かす。
`flight 0`が作る軌道に大小の粒を重ねると、金色の光の中心が白く輝く。
`flight 8`と`flight 16`では角度を8度と16度だけ戻す。
1フレームに4度進むので、小さな2粒が2フレームと4フレーム遅れて光の尾を引く。

## `yulang movie`で湖の上を飛ばす

[動画の書き出しに必要なツール](./video.md)を用意し、`scene.yu`のあるディレクトリで実行する。

```sh
yulang movie scene.yu -o scene.mp4
```

`scene.mp4`を開き、1.5秒のところで一時停止してみよう。
蛍は湖の上を右から左へ横切り、小さな光は右下に残っている。

`bpm=120`では1拍が0.5秒になる。
`\rhythm`は`division=15`で1拍を15等分するので、`x`一つがちょうど1フレームに当たる。
ここでは映像のタイミングだけを指定しているので、音は鳴らない。

## 8の字を楕円に変える

`flight`の横位置は`sin_deg(angle)`、縦位置は`sin_deg(2*angle)`で決めた。
横に1往復する間に縦に2往復するので、軌道は中央で交わる。

縦位置の`sin_deg(2*angle)`だけを`cos_deg(angle)`に替え、別の名前で書き出そう。

```sh
yulang movie scene.yu -o orbit.mp4
```

今度は3秒で楕円を1周する。
同じ1.5秒のところで止めると、蛍は楕円の一番下にいる。
ほかの作例は[ギャラリー](./gallery.md)から試せる。
