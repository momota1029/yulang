# スプライトとカメラ

`std::game`では、描画に繰り返し使う絵を**スプライト**として作れる。
絵の切り替え、クリック位置の変換、時間の計算はウィンドウを開かずに試せる。
デスクトップの例では、5枚のタイルの上で光る宝石をクリックして得点を増やす。

<ProjectPreview />

## `pixels`でパレットと文字列から絵を作る

`pixels palette rows`は文字列を上から1行ずつ読み、1文字を1画素にする。
`palette`には文字と色の組を並べる。
`ink`の引数は赤、緑、青の順で、それぞれ0から255までの整数である。

```yulang
use std::game::*

my palette = [("g",ink 255 197 69), ("w",ink 255 248 198)]
my gem = pixels palette [".g.","gwg",".g."]
say: builtin::length gem.layers
```

```text
2
```

`g`は金色、`w`は白に近い色、`.`は透明な部分を表す。
[`pixels`の実装](https://github.com/momota1029/yulang/blob/main/lib/std/game/sprites.yu)は、実際に使った記号ごとに描画用の層を一つ作る。
この絵では`g`が4か所にあっても、`w`と合わせて2層になる。

少なくとも1行を用意し、各行は空にせず文字数をそろえる。
パレットの記号には`.`以外の1文字を使い、重複を避ける。
条件に合わない場合や絵の中に未登録の記号がある場合は、実行が中断する。

## `animation_frame`でコマを選び、`sprite_at`で描く

`animation_frame elapsed_ms period_ms frames`は、経過時間に応じてリストから絵を1枚返す。
次の例では、金色の絵と中心だけが白く光る絵を200ミリ秒ごとに切り替える。
経過時間と層の数を組にして出力すると、端末でも切り替わりが分かる。

```yulang
use std::game::*

my palette = [("g",ink 255 197 69), ("w",ink 255 248 198)]
my dim = pixels palette [".g.","ggg",".g."]
my lit = pixels palette [".g.","gwg",".g."]
for ms in [0,199,200,399,400]:
    my image = animation_frame ms 200 [dim,lit]
    say (ms,builtin::length image.layers)
```

```text
(0, 1)
(199, 1)
(200, 2)
(399, 2)
(400, 1)
```

400ミリ秒で先頭の絵に戻る。
経過時間は0以上、1枚の表示時間は1ミリ秒以上の整数で指定し、絵を1枚以上渡す。

描画中に`sprite_at(zoom=6,angle=15,p,image)`を呼ぶと、絵を6倍に拡大し、時計回りに15度回して中心を`p`に置く。
`zoom`は正の有限値で、既定値は1になる。
`angle`の既定値は0度である。
同じ絵を複数の位置に描けば、タイルを並べられる。

## `on_screen`と`in_world`でクリック位置を変換する

`camera`はゲーム内の点`center`を画面上の`anchor`に合わせる。
`on_screen cam p`はゲーム内の点を画面の点に変換し、`in_world cam p`はその逆を計算する。
次の例では、倍率2のカメラを右へ10動かす。

```yulang
use std::game::*

my cam = camera {center:pt 150 90, anchor:pt 300 180, zoom:2}
my tile = pt 50 90
my a = on_screen cam tile
my moved = scroll cam 10 0
my b = on_screen moved tile
my c = in_world moved b
say (a.x,a.y)
say (b.x,b.y)
say (c.x,c.y)
```

```text
(100.0, 180.0)
(80.0, 180.0)
(50.0, 90.0)
```

同じタイルが画面上では左へ20移り、逆変換すると元の`(50,90)`に戻る。
`follow(zoom=2,f,target)`で作ったカメラでは、`target`が画面の中央に来る。
`with_camera cam:`の中で描くと、この変換をまとめて適用できる。
カメラの倍率も正の有限値にする。

`f.click`や`f.mouse`が`just p`のとき、`p`は画面上の点である。
移動するカメラで表示済みの絵に対して判定するには、その絵を描いたカメラで`in_world cam p`を計算する。

## `scenes`で得点を次のフレームに渡す

`scenes width height initial render`は、描画関数にフレームの情報と現在の状態を組にして渡す。
関数が返した値が次のフレームの状態になる。
[`enum`](./types.md)を状態に選ぶと、表題、プレイ中、結果の各画面を`case`で描き分けられる。
ここでは0点から始め、得点を5で割った余りで宝石を置くタイルを選ぶ。

[デスクトップ版の準備](./games.md)を済ませ、次のプログラムをリポジトリのルートに`gems.yu`として保存する。
`target/debug/yulang gems.yu`で起動し、左端の宝石の中心をクリックする。

```yulang-fragment
use std::game::*

my palette = [("b",ink 59 91 155), ("g",ink 255 197 69), ("w",ink 255 248 198)]
my tile = pixels palette ["bbbbb","b...b","b...b","b...b","bbbbb"]
my gems = [
    pixels palette ["..g..",".ggg.","ggggg",".ggg.","..g.."],
    pixels palette ["..g..",".gwg.","gwwwg",".gwg.","..g.."]
]
my slots = (0..<5).map: \i -> pt(50 + 50*i, 90)

scenes 600 360 0: \(f,score) ->
    my cam = follow(zoom=2,f,pt 150 90)
    my target = slots[std::int::mod score 5]
    background f: ink 12 21 48
    with_camera cam:
        for p in slots: sprite_at(zoom=9,p,tile)
        sprite_at(zoom=6,target,animation_frame f.time_ms 200 gems)
    text_at(size=24,ink=ink(178,226,255),pt(300,75),"SCORE  %{score}")
    case f.click:
        nil -> score
        just p ->
            my zone = ball(target,15,pt 0 0)
            if inside_disk(in_world cam p,zone): score+1 else: score
```

5画素四方のタイルを9倍にして、倍率2のカメラで描くと画面上の一辺は90になる。
タイルの中心の間隔は画面上で100なので、隣との間に10の隙間ができる。
得点は`with_camera`の外で描くため、カメラを動かしても位置は変わらない。

当たり判定には宝石の中心から半径15の円を使う。
`in_world`で戻した点が円の内側なら1点増え、次のフレームで宝石が右隣に移る。
円周上は得点にならない。
右端で当てると左端に戻る。

## `time_scale`で速度を変え、`replay_start`で記録の先頭に戻る

`time_scale steps percent carry`は、更新回数に速度の百分率を掛け、前回の端数を足す。
100で割った商が今回の更新回数`steps`、余りが次に渡す`carry`になる。
`steps`は0以上、`percent`は0～100、`carry`は0～99の整数を渡す。
初回の端数は0にする。

```yulang
use std::game::*

my $carry = 0
for speed in [50,0,50,100]:
    my clock = time_scale 1 speed $carry
    &carry = clock.carry
    say (clock.steps,$carry)
```

```text
(0, 50)
(0, 50)
(1, 0)
(1, 0)
```

速度50%でたまった端数の50は、一時停止中の0%でも残る。
次の50%で1回分になり、100%では毎回元の更新回数だけ進む。
`f.steps`の1回は10ミリ秒である。
一時停止中も`f.time_ms`は進むので、絵も止めるには実際に進めた回数から`animation_frame`に渡す時間を求める。

[履歴](https://github.com/momota1029/yulang/blob/main/lib/std/game/timeline.yu)に時刻を残すと、巻き戻した時点のコマを選べる。
次の例では現在を含めて3件まで記録する。

```yulang
use std::game::*

my $log = timeline 3 0
for ms in [10,20,30]:
    &log = remember $log ms
my first = replay_start $log
say first.current
say: replay_step(first).current
say $log.current
```

```text
10
20
30
```

30を追加すると最初の0が押し出されるので、`replay_start`で戻れるのは10までである。
`replay_step`で20に進めても、元の`$log.current`は30のまま残る。
[『NIGHT POST』](https://github.com/momota1029/yulang/blob/main/examples/window/night_post.yu)は時刻の計算に使う更新回数を、機体の高さや傾きと一緒に保存する。

ほかのゲームや動画は[作品集](./gallery.md)から試せる。
