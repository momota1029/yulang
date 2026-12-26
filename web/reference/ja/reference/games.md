# ゲームを作る

[`std::game`](https://github.com/momota1029/yulang/blob/main/lib/std/game.yu)の`game`は、入力を読んで1枚の絵を描く処理をフレームごとに繰り返す。
入力を読む順序や絵を表示する時点を自分で決めるには、[`std::window`](https://github.com/momota1029/yulang/blob/main/lib/std/window.yu)の`window`を使う。
当たり判定やリプレイは、ウィンドウを開かずに試せる。

[入門「日食を撮る『Solar Snap』」](./first-game.md)では、スペースキーでシャッターを切るゲームを作る。
[スプライトとカメラ](./sprites.md)では、動く宝石をクリックすると得点が増えるゲームを作る。

## `window`を有効にしてゲームを起動する

リポジトリのルートで、デスクトップ用の[CLI](./cli.md)をビルドする。
`window`は構文処理の`syntax`、画面表示のGPUI、音声再生の`playback`を含む。

```sh
cargo build --locked -p yu-core --features window --bin yulang
target/debug/yulang examples/window/tap.yu
target/debug/yulang examples/window/night_post.yu
target/debug/yulang examples/window/chimes.yu
```

ゲームは1本ずつ起動し、Escキーか閉じるボタンで終了する。
音声出力を開けないときは警告を出し、無音で続ける。

LinuxではX11またはWaylandの画面と描画用ドライバーが必要になる。
Ubuntuのビルドには`pkg-config`、`libfontconfig1-dev`、`libxcb1-dev`、`libxkbcommon-dev`、`libxkbcommon-x11-dev`、`libasound2-dev`などを使う。

## `game`でクリックした位置に丸を描く

次のデスクトップ用の例を`dot.yu`に保存し、`target/debug/yulang dot.yu`で実行する。
左クリックすると、その位置に丸が移って短い音が鳴る。

```yulang-fragment
use std::game::*

my $dot = pt 320 180
game 640 360: \f ->
    case f.click:
        nil -> ()
        just p ->
            &dot = p
            tone(440,90)
    background f: ink 15 22 42
    fill ink(255,200,85): circle $dot 18
```

[参照](./control.md)`$dot`を`game`の外で作ると、次のフレームにも位置が残る。
絵の原点は左上にあり、右へ進むと`x`、下へ進むと`y`が増える。
`circle`の`18`を`36`に変えると半径が2倍になる。

`f`は1フレーム分の入力と時間を持つ`game_frame`である。

| 式 | 読み取れる値 |
| --- | --- |
| `f.click` | 最も古い未読の左クリックの位置`just p`。なければ`nil` |
| `f.mouse` | 現在の位置`just p`。絵の外や未観測なら`nil` |
| `held f "up"` | 上矢印キーを押しているか |
| `pressed f "space"`、`released f "space"` | 前回の読み取りからスペースキーを押したか、離したか |
| `f.time_ms`、`f.dt` | ウィンドウを開いてからのミリ秒数と、前回からの秒数（初回は0、最大0.05） |

短く押したときは、同じフレームで`pressed`と`released`の両方が真になることがある。
描画中に`next`で次のフレームへ進むか、`last`で終了すると、そのフレームの絵は表示しない。
それまでの変数の更新や音の要求は残る。

## `inside_disk`で動く的への命中を判定する

[『TAP』](https://github.com/momota1029/yulang/blob/main/examples/window/tap.yu)は、直前に描いた的の位置と`f.click`を使って判定してから的を動かす。
`inside_disk`で半径5の的の内側と円周上を試せる。

```yulang
use std::game::*

my target = ball(pt 20 30,5,pt 0 0)
say: inside_disk(pt 23 33,target)
say: inside_disk(pt 23 34,target)
```

```text
true
false
```

`(23,34)`は中心からちょうど5離れているので、命中に含めない。
`ball`の最後の引数は速度で、`pt 0 0`なら静止した状態から始まる。

`advance_frame f room disks`は10ミリ秒ずつ`f.steps`回、球を動かす。
更新回数は1フレームに0～5回で、10ミリ秒未満の端数を次回に繰り越す。
戻り値の`bodies`を次のフレームに渡し、`impacts`から途中の衝突を取り出す。
各更新の終点で重なりを調べるため、速い球はピンをすり抜けることがある。

## 『NIGHT POST』で飛行を巻き戻す

[『NIGHT POST』](https://github.com/momota1029/yulang/blob/main/examples/window/night_post.yu)ではスペースキーで出発し、上下の矢印キーで5か所の明かりの間を飛ぶ。
Pキーで一時停止と再開を切り替え、Sキーを押している間は4分の1の速度で進む。
左矢印キーで巻き戻し、離すとその位置から操縦できる。
Rキーを押すと記録の先頭から無音で再生する。

`scenes`の描画関数は`(f,scene)`を受け取り、次の場面を返す。
飛行中は10ミリ秒ごとに位置や得点を`timeline`の履歴へ保存する。
次の例では高さだけを記録し、巻き戻した位置から別の高さへ進む。

```yulang
use std::game::*

my start = timeline 3 210
my up = remember start 208
my back = rewind up
say back.current
say: replay_step(back).current
my down = remember back 212
say: replay_step(down).current
```

```text
210
208
212
```

`timeline 3 210`は`210`から始まり、現在の値を含めて最大3件を保持する。
`rewind`や`replay_step`は新しい履歴を返す。
巻き戻した後に`remember`を呼ぶと、そこから先の記録を置き換える。
`down`の履歴には次の値がないので、最後の`replay_step`は`212`で止まる。

コースを変えるには、`gates`で各通過点の高さを、`gap`で中心から上下に許すずれを調整する。
`with_camera`の中に機体とコースを描き、外に得点を描くと、画面をスクロールしても得点の位置は変わらない。

## 『CHIMES』で衝突音を鳴らさずに軌道を比べる

[『CHIMES』](https://github.com/momota1029/yulang/blob/main/examples/window/chimes.yu)では盤面をクリックして球を落とし、5本のピンを光らせる。
マウスを止めると、次の球の軌道が水色の破線で1.2秒先まで伸びる。
金色の線の下をクリックして軌道を固定し、別の列にマウスを動かすと2本の軌道を比べられる。

`window`の中で`next_frame()`を待ち、`frame_timing`で更新回数を求める。
`hover()`で位置を調べ、`present_overlay`で盤面に予測を重ねてから`poll_click()`でクリックを読み取る。
クリックがなければ`nil`が返るので、球の移動を続けられる。

予測と実際の投球は同じ`roll`で衝突を計算する。
予測では`record_sounds`で音の要求を受け取り、音が鳴る区間の終点に白い輪を描く。
次の例は音声機器を使わず、計算結果と要求した音の長さを確かめる。

```yulang
use std::window::*

{
    my (score,sounds) = record_sounds:
        tone(440,90)
        1
    say score
    say sounds[0].ms
}
```

```text
1
90
```

`record_sounds`は[エフェクト](./effects.md)`speaker`の要求を順に記録する。
予測では得点を更新する処理も呼ばないため、軌道を比べても得点は増えない。
ピンの配置を変えるには、`pins`の中で各ピンの座標を変更する。

## ウィンドウを開かずに入力を試す

`--features syntax`でビルドしたCLIでも、ゲームの型検査と入力を指定したテストを実行できる。
リポジトリのルートで次のコマンドを実行する。

```sh
target/debug/yulang check examples/window/night_post.yu
target/debug/yulang check examples/window/chimes.yu
target/debug/yulang examples/window/replay.yu
target/debug/yulang examples/window/futures.yu
```

[`replay.yu`](https://github.com/momota1029/yulang/blob/main/examples/window/replay.yu)は`click()`の続きを左右の2か所で再開し、`[left, right]`を出力する。
[`futures.yu`](https://github.com/momota1029/yulang/blob/main/examples/window/futures.yu)は同じ盤面から左、右、左の順に投げる。
1投目と3投目の位置と音の記録が一致することを確かめられる。
