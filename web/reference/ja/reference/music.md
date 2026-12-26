# 音楽の譜面と演奏

`std::mark::score`で音の高さや長さを決め、`std::mark::performance`で各声部を組み合わせる。
譜面の検査には`yulang run`、WAVへの書き出しには`yulang wav`、直接再生には`yulang play`を使う。
譜面を調べるだけなら、スピーカーや動画用のツールは要らない。

[入門「一つの和音で音色を聴き比べる」](./first-music.md)では、同じ譜面を二つの音色で鳴らす。

## `read_score`で和音と休符を読む

次の例は和音を2マス伸ばし、2マス休む。
`cells`は休符を含む全体のマス数で、`events`には音を鳴らし始めるたびに1件ずつ記録が入る。

`read_score("…")`の[丸括弧](./functions.md)を付けると、調律や基準音には既定値を使える。

```yulang
use std::mark::score::*

my part = read_score("0,4,7 - | . .")
my chord = part.events[0]
say part.cells
say (chord.start, chord.stop)
say: chord.tones.map: \t -> t.step
say: highest_hz: read_score(". .")
```

```text
4
(0, 2)
[0, 4, 7]
nil
```

`start`は0から数え、`stop`の位置は含めない。
この和音が鳴るのは0番と1番のマスで、2番から休符になる。
`highest_hz`は最高音の周波数を`just`で包む。音高がなければ`nil`を返す。

| 記法 | 意味 |
| --- | --- |
| `0`、`4`、`-1` | 既定では基準音からの半音数。`read_score(root=69,"0")`の基準音は440 Hz。 |
| `0,4,7` | コンマで区切った音を同時に鳴らす。 |
| `-`、`.` | 単独のハイフンは直前の音を1マス延ばす。ピリオドは1マス休む。 |
| `\|` | 読みやすい位置で区切る。マス数は増えない。 |
| `read_drums "X.x."` | 打楽器の譜面を読む。`X`は強い打音、`x`は通常の打音、`.`は休符。 |

## `note`、`pause`、`phrase`で演奏を書き、`fold_music`で長さを数える

`std::mark::music`の`note 0 2`は中央のドを2マス鳴らす。最初の数は中央のドからの半音差である。
`pause 1`で1マス休み、`phrase`で手持ちの譜面を和音や調律ごと差し込む。
`note`と`pause`の長さには正の整数を指定する。

```yulang
use std::mark::music::*
use std::mark::score::*

my exercise() =
    note 0 2
    pause 1
    phrase: read_score("0,4,7 -")

my part = transcribe: exercise()
my count(acc:int, piece:score) = acc + piece.cells
say part.cells
say: builtin::length part.events
say: fold_music 0 count: exercise()
```

```text
5
2
5
```

`exercise`は`playing`という[エフェクト](./effects.md)で音符や休符を送る。
`transcribe`はそれらを一つの譜面につなぐ。全体は2＋1＋2で5マスだが、音が鳴り始めるのは単音と和音の2回である。
`fold_music`は休符を含む3回の呼び出しごとに`count`へそれまでの合計と今回の譜面を渡す。
この例では`exercise()`を2回実行する。一度の演奏を使い回すには`part`を保存しておこう。

[`garden.yu`](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/garden.yu)は同じ演奏を譜面と花の絵に変える。
音の出る瞬間に絵を動かす例は[ベルと波紋の入門](./first-sync.md)にある。

## `track`、`parallel`、`sequence`で演奏を組む

`track`は譜面に音色を割り当て、1拍を`division`マスに分ける。既定は2マス。
`parallel`は同時に始めて最長の声部が終わるまで待つ。
`sequence`は前の演奏が終わったところで次の演奏を始める。

```yulang
use std::mark::score::*
use std::mark::performance::*

my part = read_score("0,4,7 - | . .")
my a = keys part
my b = track(division=1, "glass", part)
my together = parallel [a, b]
my in_order = sequence [a, b]
say (together.cells, in_order.cells)
say: beats together == 4.0
say: beats in_order == 6.0
```

```text
(8, 12)
true
true
```

同じ4マスでも、`a`は2拍、`b`は4拍になる。
組み合わせると1拍の分割数は両者の最小公倍数の2にそろう。
したがって同時なら4拍で8マス、順番なら6拍で12マスになる。
`parts together`では短い声部の末尾も休符でそろう。

## `yulang wav`でWAVに書き出す

次の原稿を`song.yu`に保存する。`write_audio`で毎分の拍数を指定し、`conduct`で演奏を出力する。
`gain`は音量、`pan`は左右の定位で、`0`は中央になる。

```yulang-fragment
use std::mark::score::*
use std::mark::performance::*
use std::mark::movie::*

my part = read_score("0,4,7 - | . .")
my song = track(gain=35, pan=0, "glass", part)
write_audio 120
conduct song
```

```sh
yulang wav song.yu -o song.wav
```

毎分120拍で2拍なので、末尾の休符を含めて1秒になる。
`write_audio 60`に変えると2秒になる。
出力は48 kHz、16ビットのステレオPCM。`-o`を省くと、原稿の拡張子を`.wav`に替えた場所に書き出す。
ネイティブ版の[CLI](./cli.md)では`syntax`機能で書き出せる。PythonやFFmpeg、組版用の書体は不要である。

## `gain`、`pan`、`tempo`を拍に合わせて変える

[「Breeze」の作例](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/breeze.yu)では、音量が上がって下がる間に音の位置が左から右へ移る。
音量には`gain`（0～200）、定位には`pan`（−100～100）、毎分の拍数には`tempo`（1～600）を使う。

`ramp 8 80 140`は8拍かけて80から140まで直線的に変化する。
`curve 8`に関数を渡すと、開始から終了までの進み具合を0.0から1.0で受け取り、8分の1拍ごとに値を計算する。
変化が演奏より短いときは最後の値を保つ。

合奏全体を加速するには`tempo (ramp 8 80 140): parallel [a, b]`と書く。
`parallel`の入力のうち、テンポを指定できるのは一つだけである。
別々の音量で重ねるには、各声部に`gain`をかけてから`parallel`に渡す。

## `yulang play --watch`で編集しながら聴く

直接再生には`playback`機能が必要になる。[ゲーム](./games.md)用の`window`機能にも含まれる。
Linuxではビルド時にALSAの開発ファイルと`pkg-config`、再生時に既定の音声出力が必要になる。
リポジトリのルートで次のコマンドを実行すると、[演奏の作例](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/band.yu)を検査してから繰り返し再生できる。

```sh
cargo build --locked -p yu-core --features playback --bin yulang
target/debug/yulang test examples/yumark_movie/band.yu
target/debug/yulang play examples/yumark_movie/band.yu --watch
```

`--watch`を省くと1回だけ再生する。
繰り返し再生中に指定したファイルの内容を変えて保存すると、プログラムを再実行し、準備ができた演奏に次の周回から切り替える。
型エラーなどで演奏を作れなければ、前の演奏が続く。終了はCtrl+C。
読み込んだ別のファイルだけを変えても再実行されない。
ファイルへの書き込みなども再実行されるので、信頼できる原稿を使う。

## 音色、調律、動画の例を探す

| 目的 | 関数と作例 |
| --- | --- |
| 伸ばした音の音色を変える | [`morph`](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/morph.yu)は二つの音色の混合比を指定した拍数で変える。 |
| 調律を変えて聴き比べる | [`retune`と`adaptive`](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/retune.yu)には、それぞれ元の12平均律の譜面を渡す。 |
| 鳴っている音を図に示す | [`piano_roll`と`perform`](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/score_view.yu)に同じ譜面を渡す。 |

台詞や外部音源を含む原稿は[動画](./video.md)の手順で`yulang movie --score`を使う。
`score.wav`には合成した演奏が入り、`mix.wav`には台詞や効果音も入る。
[譜面と音色の詳しい作例](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/score.md)で分割数や音色の設定を調べられる。
