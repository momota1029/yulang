# ベルの音に波紋を合わせる

「1 回目」の文字が出てから、少し遅れてベルが鳴る。
この4秒の作例では、演奏の始まりに文字を出し、音が鳴るたびに波紋を広げる。
最初の休符の長さを変えて、文字と波紋が出る時間を比べてみよう。

<ProjectPreview />

## `mark`で演奏に名前を付ける

[ベルの原稿](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/echo.yu)の演奏だけを取り出す。
`mark "ベル"`で一つの演奏に名前を付け、`sequence`で2回続ける。
次の例を`timing.yu`に保存し、[`yulang run timing.yu`](./cli.md)で実行しよう。

```yulang
use std::mark::score::*
use std::mark::performance::*

my bell = mark "ベル": track(gain=50,"tines",read_score(". 0 . 7 . 14 - -"))
my song = sequence [bell,bell]
say: beats song
for m in song.marks:
    say (m.name, m.start, m.cells)
    say m.attacks
```

```text
8.0
(ベル, 0, 8)
[(1, false), (3, false), (5, false)]
(ベル, 8, 8)
[(9, false), (11, false), (13, false)]
```

最初の数値は演奏全体の拍数である。
`marks`には演奏を置いた回数だけ記録が入る。
`start`は開始位置、`cells`は長さで、どちらも[譜面のマス](./music.md)を単位とする。

`attacks`の各組は、演奏全体の先頭から数えた発音位置とアクセントの有無を示す。
各回の先頭が休符なので、最初の音は0から数えて1番と9番のマスで鳴る。
末尾のハイフンは直前の音を伸ばすため、発音回数は増えない。

## `\on`で回数を表示し、`\hits`で光と波紋を出す

次の原稿を`echo.yu`に保存しよう。
`\on("ベル")`と`\hits("ベル")`は同じ名前を参照する。
`\on`の中の`\pop`は区間の先頭で「1 回目」「2 回目」を順に表示する。
`\hits`の中の`\ripple`と`\burst`は発音の瞬間に一緒に始まる。

```yulang-fragment
use std::mark::score::*
use std::mark::performance::*
use std::mark::movie::*
use std::mark::drawing::ink

my bell = mark "ベル": track(gain=50,"tines",read_score(". 0 . 7 . 14 - -"))
my song = sequence [bell,bell]
write_movie(bpm=120,hosts=false,manuscript::get())

...

\stage(ink 12 28 46)

\on("ベル"):
    \pop(y=96,size=32)[1 回目|2 回目]

\conduct(song)

\hits("ベル"):
    \ripple(y=230,ink=ink(104,244,202),104)

    \burst(y=230,ink=ink(255,213,105),70)
```

`\conduct(song)`は演奏をこの区間に置く。
名前を使う命令は同じ区間なら`\conduct`の前後どちらにも置ける。
`\hold`や台詞で区間を閉じると名前を参照できなくなる。
和音はまとめて1回と数え、同じ名前の発音が同じフレームに重なったときも演出は1回だけ始まる。

## 4秒のMP4を書き出す

[動画の出力環境](./video.md)を用意し、原稿を置いたディレクトリで実行する。

```sh
yulang movie echo.yu --score -o echo.mp4
```

`echo.mp4`を再生すると、2秒で「2 回目」に切り替わる。
`--score`を付けると`echo.movie/score.wav`で演奏だけを聴ける。
`echo.movie/timing.json`の`effects`で、`on`と`hits`の`frame`を比べよう。

| 命令 | 1回目 | 2回目 |
| --- | --- | --- |
| `\on` | 0 | 60 |
| `\hits` | 8、22、38 | 68、82、98 |

毎分120拍で1拍は0.5秒。1拍に2マス入るので、最初の休符は0.25秒になる。
毎秒30フレームの映像では、最初の波紋は第8フレームから見える。

## 最初の音を文字と同時に出す

`read_score`の先頭の`. 0`を`0 -`に替える。
発音を1マス早め、元の発音位置ではその音を伸ばす。
次のコマンドで、映像を書き出す前に時刻を確かめられる。

```sh
yulang movie echo.yu --plan -o moved.mp4
```

`moved.movie/timing.json`では各回の最初の発音だけが第0、第60フレームに移り、文字と波紋が同時に出る。
残りの発音位置と全120フレームの長さは変わらない。

[位置と音量を絵にも使う例](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/labels.yu)では、`pan`と`gain`に渡す曲線を`\orb`にも渡し、音の移動を玉の位置と半径で表す。
ほかの完成例は[作品集](./gallery.md)にある。
