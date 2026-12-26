# 一つの和音で音色を聴き比べる

同じ高さ、同じ長さの和音を、`keys`と`glass`の順に鳴らそう。
音の立ち上がりと、余韻が消えていく様子に耳を澄ませてみよう。

<ProjectPreview />

## 和音を3マス伸ばす

ド、ミ、ソの3音を重ねる。
`read_score`の`root=60`は、中央のドを基準にする指定だ。
`0,4,7`は、そのドから半音いくつ分だけ高いかを表す。
コンマで区切ると3音が同じマスに入り、一緒に鳴り始める。

短い例は一つずつ`main.yu`に保存して、[`yulang run main.yu`](./cli.md)で実行しよう。
最初の二つの例では音を出さずに、音の長さや鳴る順序を調べる。

```yulang
use std::mark::score::*

my chord = read_score(root=60, "0,4,7 - - .")
say chord.cells
say: chord.events.map: \e -> (e.start, e.stop)
```

```text
4
[(0, 3)]
```

二つのハイフンで、第0マスから始まる和音を第1、第2マスまで伸ばす。
最後のピリオドは1マス分の休符だ。第3マスの頭で和音が終わる。

## `sequence`で二つの音色を順に鳴らす

同じ譜面を`track`に2回渡し、音色を替える。
聴き比べるときに途中で音量設定が変わらないように、`gain`はどちらも35にそろえる。

```yulang
use std::mark::score::*
use std::mark::performance::*

my chord = read_score(root=60, "0,4,7 - - .")
my a = track(gain=35, "keys", chord)
my b = track(gain=35, "glass", chord)
my pair = sequence [a, b]
say (chord.cells, pair.cells)
say: beats pair
say: beats: parallel [a, b]
```

```text
(4, 8)
4.0
2.0
```

一つの演奏は4マスで、既定では1拍に2マス入るから、長さは2拍になる。
`sequence`なら3拍目から二つ目の音色が鳴り、`parallel`なら1拍目から両方が鳴る。

## 3秒のWAVファイルに書き出す

次のプログラムを`chord.yu`に保存しよう。
ネイティブ版のCLIがあれば、音声出力のない環境でもWAVファイルを作れる。
`write_audio`でテンポを毎分80拍に決め、`conduct`に二つの演奏をつないだ結果を渡す。

```yulang-fragment
use std::mark::score::*
use std::mark::performance::*
use std::mark::movie::*

my chord = read_score(root=60, "0,4,7 - - .")
my a = track(gain=35, "keys", chord)
my b = track(gain=35, "glass", chord)
my pair = sequence [a, b]

write_audio 80
conduct pair
```

```sh
yulang wav chord.yu -o chord.wav
```

`chord.wav`を開いて、小さな音量から聴いてみよう。
1拍は60÷80＝0.75秒だ。ちょうど半分の1.5秒で`glass`が鳴り始め、3秒で再生が終わる。

## 二つの音色を重ねる

`sequence [a, b]`を`parallel [a, b]`に替えよう。
聴き比べられるように、最初の録音を残して別のファイルに書き出す。

```sh
yulang wav chord.yu -o together.wav
```

`together.wav`では二つの音が同時に立ち上がり、1.5秒で再生が終わる。
`b`だけ`gain`を35から10に下げても、二つ目の音色を聴き分けられるだろうか。

左右の定位やテンポを変えるには[音楽の譜面と演奏](./music.md)を参照しよう。
ほかの作品は[作品集](./gallery.md)から選べる。
