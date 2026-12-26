# Yulang の絵を動かして音を鳴らす

[![CHIMES で左から落とす紫の実線と、右から落とす水色の破線を比較する](chimes.png)](chimes.yu)

[CHIMES](chimes.yu) では、なるべく少ない投数で五つのピンを光らせる。
最初の一球は自動で落ち、盤面をクリックするとその列の上から新しい球が落ちる。
マウスを動かすと、次の一球の軌道が水色の破線で 1.2 秒先まで伸びる。
白い小さな輪は、音が鳴る区間の終わりに球がいる位置を示す。

二つの列を比べるには、候補の一つを選んで、その列のまま金色の線より下の帯をクリックする。
その予測が紫の実線で残る。別の列にマウスを動かし、水色の破線と比べてから、
投げたい列の盤面をクリックする。帯をもう一度クリックすれば、投げずに固定を解除できる。
予測や固定だけでは投数も得点も変わらず、予測の音も鳴らない。落下中の球はその間も動く。

金色のピンに当たると音が鳴って緑に変わる。一球で複数のピンに当てるには、少し中心を外して狙う。
`THIS DROP` はその一球で初めて光らせた本数、`DROPS` は投数、`PINS` は光った本数の合計を示す。
五つすべてを光らせた後のクリックが次のゲームの一投目になる。
左のピンは左から、右のピンは右から聞こえる。勢いの弱い衝突ほど音も小さくなる。

[![PAPER BEAT で三つの点を押すと線が緑に変わり、四つ目が金色に光る](paperbeat.png)](paperbeat.yu)

[八つの点を結ぶゲーム](paperbeat.yu)では、金色の点を左から順にクリックする。
一つ目で計時が始まり、八つ目で止まる。途中で外すたびに 1 秒加算する。
ゴール後にもう一度クリックすると最初に戻る。Esc または窓の閉じるボタンで終了する。
[動画の PAPER BEAT](../yumark_movie/README.md) から着想を得た、音を使わない作例である。

## 起動する

リポジトリのルートで実行する。デスクトップ版の CLI は `window` 機能に GPUI と構文処理を含む。

```sh
cargo build --locked -p yu-core --features window --bin yulang
target/debug/yulang examples/window/chimes.yu
target/debug/yulang examples/window/paperbeat.yu
```

Linux では X11 または Wayland の画面、描画用ドライバーと開発用ライブラリが必要になる。
Ubuntu での依存には pkg-config、libfontconfig1-dev、libxcb1-dev、libxkbcommon-dev、
libxkbcommon-x11-dev、libasound2-dev がある。初回のビルドでは GPUI とその依存もコンパイルする。
音声出力を開けないときは警告を一度出し、無音で続ける。
`syntax` だけの CLI でも物理計算、型検査と後述の分岐例を実行できる。

## 球を一歩進める

```yulang
use std::physics::*
use std::mark::drawing::*

my room = arena(pt 0 0, pt 640 360, pt 0 1000, 0.8)
my disks = [ball(pt 120 345,10,pt 0 500), peg(pt 320 180,25)]
my step = advance room 0.01 disks
say step.bodies[0].velocity.y
for hit in step.impacts:
    say hit.speed
```

重力により下向きの速さが 500 から 510 に増し、床で反発する。出力は `-408.0` と `510.0` になる。
続きを計算するには `step.bodies` を次の `advance` に渡す。窓や時計、音声出力への依存はない。

- `arena` に左上と右下、加速度、反発係数（0～1）を渡す。距離は絵の座標、時間は秒で測る。
- `ball` は中心、半径、速度を受け取る。球はすべて同じ質量とする。`peg` は中心と半径を受け取り、動かない。
- 衝突には元のリストの添字 `a` と `b`、接点 `position`、接近速度の法線成分 `speed` がある。
  壁のとき `b` は `-1` になる。静止した接触や離れる途中の重なりは通知しない。
- `advance_steps room 0.01 3 disks` は 0.01 秒の更新を 3 回行い、最後の状態と
  途中で起きたすべての衝突を順に返す。回数が 0 なら状態はそのままで、衝突の列は空になる。
- 各ステップの終点で重なりを調べるため、速い球はすり抜けることがある。
  CHIMES は経過時間を 10 ミリ秒ずつに分け、端数を次のフレームに繰り越す。
  長時間の停止後には一度に最大 50 ミリ秒分を進める。

## 窓で音を鳴らす

```yulang
use std::window::*

window 320 200:
    tone(gain=25,pan=-60,440,180)
    click()
```

`tone(440,180)` は 440 Hz の減衰音を 180 ミリ秒鳴らす。周波数は 16～16000 Hz、
長さは 1～10000 ミリ秒。`gain` は 0～100、`pan` は左端 −100、中央 0、右端 100 とする。
再生の終了は待たない。最大 16 音が重なり、窓を閉じると途中の音も止まる。
上の例で `click()` があるのは音が鳴る間も窓を開いておくためである。

録音した効果音を使う場合は、例えば `base64 tap.wav > tap.wav.b64` でテキストに変換しておく。
16 ビット整数 PCM の WAV、モノラルまたはステレオ、8～96 kHz、最大 10 秒、
Base64 にした後で改行も含めて 3 MiB までを扱う。

```yulang
use std::window::*

my data = std::io::file::read_text:
    std::text::path::of_bytes: std::text::str::to_bytes "tap.wav.b64"
window 320 200:
    play_wav(gain=80,pan=30,data)
    click()
```

`tone` と `play_wav` はそれぞれ `speaker::strike` と `speaker::sample` を要求する。
通常の `catch` で音の要求を記録すれば、実機で鳴らさずに順序や値を調べられる。
物理計算と再生の関係は[設計メモ](../../notes/design/2026-12-26-window-physics.md)を参照。

## クリックを待つ

[follow.yu](follow.yu) を実行すると、最初に中央に丸が現れる。左ボタンを押すと丸がその場所に移る。

```yulang
use std::window::*
use std::mark::drawing::*

my sun = ink 255 207 67

my follow p =
    present: drawing 640 360:
        fill sun: circle p 12
    follow: click()

window 640 360:
    follow: pt 320 180
```

`window` の二つの整数は初期の幅と高さで、各 1～8192 を指定できる。
本文が終わると窓が閉じる。一枚の絵を表示し続けるには、描いた後で `click()` などの入力を待つ。
同時に開ける窓は一つである。

| 呼び出し | 動作 |
| --- | --- |
| `present pic` | `drawing` が返した絵を、次に表示する一枚として渡す。描画の完了は待たない。 |
| `present_overlay base overlay opacity` | 同じ寸法の絵を二枚重ねて一度に渡す。上の絵の線、塗り、文字それぞれの不透明度を 0（透明）から 1（不透明）で指定する。 |
| `click()` | 左ボタンの押下を一件取り出す。なければ待つ。 |
| `poll_click()` | 待たずに一件を `just p` で返す。なければ `nil` を返す。 |
| `hover()` | クリックを消費せず、現在のマウス位置を `just p` で返す。最初の移動や押下の前、余白や窓の外では `nil` を返す。 |
| `next_frame()` | 次のフレームを待ち、窓を開いてからの経過ミリ秒を整数で返す。 |

作図の原点は左上で、右と下が正方向である。大きさの比率を保って絵全体を中央に置く。
押した位置は絵の座標に戻して整数に切り下げる。余白を押しても入力にならない。
未読の押下は先着 256 件まで保持し、空きができるまで後続を受け付けない。
窓のサイズ変更や再描画で入力を消費することはない。

GPUI にはパスの線、塗り、破線、三次ベジェ曲線と一行の文字を渡せる。文字は画面の書体で描く。
紙面用の QR コード、段落の組版、動画の音声出力はこの窓では扱わない。

## 窓を開かず、左右両方を試す

[replay.yu](replay.yu) は `click()` が送る `pointer::read` の継続を、
左と右の二か所で再開する。表示は `[left, right]` となる。

```sh
target/debug/yulang examples/window/replay.yu
```

## 同じ盤面から投げ分ける

[futures.yu](futures.yu) では、球が天井に当たってから一度だけ `click()` を呼ぶ。
`try_shots` がその先を左、右、もう一度左の順に再開する。
窓や音声出力がなくても実行できる。

```sh
target/debug/yulang examples/window/futures.yu
```

```text
pin 1   x 35.0   Hz [200.0, 440.0]
pin 2   x 65.0   Hz [200.0, 660.0]
pin 1   x 35.0   Hz [200.0, 440.0]
```

どの投球にも天井の音が一つある。左のピンに当たると 440 Hz、右なら 660 Hz の音が続く。
三投目は一投目と同じ位置に戻り、二投目の音は残らない。

```yulang
my futures = try_shots: record_sounds: simulate room 0.125 start: shot()
```

- `simulate room dt start` の中では、`body_at i` で現在の球やピンを読み、`set_body i disk` で
  その一つを置き換える。`step_world n` は `advance_steps` と同じ計算で盤面を更新し、
  今回の `n` 歩で起きた衝突を順に返す。`simulate` の結果は本体の戻り値になる。
- `record_sounds` は本体の戻り値と音の要求列の組を返す。各要求に `gain` と `pan` があり、
  `is_wav` が真なら `data`、偽なら `hz` と `ms` を読む。WAV の復号や再生は行わない。
- これらを `try_shots` の内側に置くと、クリック時点の盤面と音の記録が一緒に継続に入る。
  すでに窓に送った絵や、スピーカーから出た音を巻き戻す機能はない。

[テスト](../../crates/yu-core/tests/script_window_host.rs) ではホストの応答を用意し、
同じゲームでの打ち損じ、完走、再開と、入力待ちのまま閉じる場合を検査する。
[設計メモ](../../notes/design/2026-12-26-window.md) に実行環境と核の分担を記す。
