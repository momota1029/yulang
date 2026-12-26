# 日食を撮る『Solar Snap』

夕暮れの山の上で、月が太陽を横切る。
スペースキーでシャッターを切り、太陽の光が細い輪になる瞬間を狙う。
月が左から右へ進む間に撮れるのは1回だけだ。

<ProjectPreview />

## 月の位置から得点を決める

画面の幅は800で、太陽の中心は左端から400の位置にある。
月の中心の横座標を`x`とする。
太陽の中心とのずれが10以内なら3点、10を超えて30以内なら1点、それより遠ければ0点にする。

まず、得点を計算する部分だけを`points.yu`に保存し、[CLI](./cli.md)で`yulang run points.yu`を実行する。
ここではウィンドウを開かずに、得点が変わる境目を確かめられる。

```yulang
my points x =
    if x < 370 or x > 430: 0
    elsif x < 390 or x > 410: 1
    else: 3

say: points 368
say: points 370
say: points 400
say: points 412
```

```text
0
1
3
1
```

`x`が368なら中心まであと32なので、まだ得点にならない。
370で1点が入り、400で撮ると満点になる。
中心を過ぎた412でも1点が入る。

## 月を右へ動かし、左端に戻す

位置を覚えておくには、[参照](./control.md)を使う。
`my $x = 716`で初期位置を決め、`$x`で今の値を読み、`&x += 2`で2だけ右へ動かす。

月が右端に近づいたところから、3フレーム分の動きを試す。
`points.yu`の内容をこの例に置き換えて同じコマンドで実行する。

```yulang
my $x = 716
for steps in [1, 1, 2]:
    &x += 2*steps
    if $x > 720:
        &x = 80
    say $x
```

```text
718
720
80
```

720に達したときはまだ右側にいる。
次に724まで進むと、画面の左側の80に戻る。
月の半径は77なので、中心を80～720の範囲に置けば月全体が見える。

実際のゲームでは、リストの代わりに`f.steps`から更新回数を受け取る。
1回の更新は10ミリ秒に当たる。
移動量を`2*f.steps`にすると、更新が2回分たまったフレームでは4進む。

## 1回だけシャッターを切る

`pressed f "space"`は、前のフレームから今までにスペースキーを押したときに真になる。
月が左側に戻るまで2回目の撮影を防ぐため、撮影済みかどうかを`$taken`に覚えておく。

`game 800 450: \f ->`の下で、次の処理をフレームごとに繰り返す。

1. スペースキーを押し、まだ撮影していなければ、`points $x`を合計点に加える。
   0点でも`&taken = true`にする。
2. 月を右へ動かす。
   左側に戻ったら`&taken = false`にして次の撮影を受け付ける。
3. `sky f`で空と太陽と山を描き、その上に月と得点を描く。

移動の前に得点を計算するので、シャッターを切ったときに見えていた月の位置で判定できる。
撮影結果は点数で表示し、画像ファイルは保存しない。

日食の光の輪は、大きさの違う円を重ねて描く。
`fill`で半径90の太陽の上に半径77の月を描くと、中心が重なっても縁に光が残る。
最後に`paint`で月の輪郭をミントグリーンでなぞる。

## `target.yu`を起動して難しさを変える

完成版の`target.yu`をダウンロードするか、下のプログラム全体を同名のファイルに保存する。
Yulangのリポジトリのルートにファイルを置き、[デスクトップ版の準備](./games.md)を済ませてから実行する。

```sh
cargo build --locked -p yu-core --features window --bin yulang
target/debug/yulang target.yu
```

画面の下に`SPACE    Take a photo`と表示されたら、月と太陽を見てスペースキーを押す。
右上の`SCORE`は合計点で、月が左側に戻っても残る。
Escキーで終了する。

```yulang-fragment
use std::game::*

my points x =
    if x < 370 or x > 430: 0
    elsif x < 390 or x > 410: 1
    else: 3

my night = ink 16 22 50
my cream = ink 255 242 204
my gold = ink 255 192 83
my mint = ink 109 240 208
my sun = pt 400 210

my sky f =
    background f: ink 36 36 82
    for p in [pt 56 157,pt 116 235,pt 190 106,pt 257 180,pt 572 138,
              pt 643 209,pt 687 89,pt 741 169,pt 542 251,pt 212 263]:
        fill cream: circle p 2
    for r in [106,128,150]:
        paint pen(width=2,ink 96 75 132): circle sun r
    fill ink(254,104,87): circle sun 90
    fill gold: circle sun 83
    fill cream: circle sun 72
    fill ink(117,81,149): polygon [pt 0 275,pt 135 234,pt 379 348,
        pt 654 248,pt 800 307,pt 800 450,pt 0 450]
    fill ink(68,58,117): polygon [pt 0 306,pt 194 356,pt 311 311,
        pt 510 363,pt 739 272,pt 800 294,pt 800 450,pt 0 450]
    fill night: polygon [pt 0 330,pt 127 302,pt 370 385,pt 591 336,
        pt 734 365,pt 800 324,pt 800 450,pt 0 450]

my $x = 80
my $score = 0
my $taken = false
my $message = "SPACE    Take a photo"

game 800 450: \f ->
    if pressed f "space" and not $taken:
        my n = points $x
        &score += n
        &taken = true
        &message = if n == 0: "Miss" else: "Nice shot    +%{n}"

    &x += 2*f.steps
    if $x > 720:
        &x = 80
        &taken = false
        &message = "SPACE    Take a photo"

    sky f
    my moon = pt $x 210
    fill night: circle moon 77
    paint pen(width=3,mint): circle moon 77
    text_at(size=25,ink=cream,pt 117 40,"SOLAR SNAP")
    text_at(size=21,ink=mint,pt 701 40,"SCORE   " + $score.show)
    text_at(size=21,ink=cream,pt 400 413,$message)
```

月が速すぎるときは`&x += 2*f.steps`を`&x += f.steps`に変えて、もう一度`target/debug/yulang target.yu`を実行する。
月の速さが半分になり、3点を狙える時間が約2倍になる。

[作品ギャラリー](./gallery.md)に戻る。
