# 音符を並べ、絵を動かす

[6 秒の聴き比べ](third.yu)は声も外部の楽曲も使わない。[PAPER BEAT](paperbeat.yu)は二人が原稿の仕組みを紹介する 44 秒の動画。どちらも原稿中の音符から音を合成する。[書き出し環境の準備](README.md#最初の書き出し)を済ませ、リポジトリのルートで実行する。

~~~sh
target/debug/yulang movie examples/yumark_movie/third.yu --score -o third.mp4
target/debug/yulang movie examples/yumark_movie/mirror.yu --score -o mirror.mp4
target/debug/yulang movie examples/yumark_movie/paperbeat.yu --score -o paperbeat.mp4
~~~

`--score` で書き出す `paperbeat.movie/score.wav` には、`play`、`drum`、`perform` の演奏が入る。`mix.wav` は台詞、効果音、外部の音楽も含む。両方とも 48 kHz、16 ビットのステレオ PCM で、音量の上限を別々に調整する。`--plan` と併用すると映像を圧縮せずに楽譜を試せる。台詞があれば尺を決めるために音声合成も行う。

## 8 音の高さを反転する

[音のかがみ](mirror.yu)の冒頭で、`motif` の数を一つ変えてみよう。8 音のまま、各音を 0 から 12 の間に取る。
最初の 4 秒は元の旋律、次の 4 秒は高さを反転した旋律、8 秒からは両方が同時に鳴る。
たとえば 2 音目を 3 から 5 に変えると、反転した旋律の同じ位置は 9 から 7 に変わる。

~~~text
use std::mark::score::{melody, score}

my motif = [0, 3, 7, 10, 9, 7, 2, 5]
my reply = motif.map: \x -> 12 - x
my first = melody(root=62, motif)
my second = melody(root=62, reply)
~~~

`\perform(division=1,sync=true,first)` で 1 拍に 1 音ずつ鳴らす。図の点には各音の
`start` と `tones[0].step` を使う。この作例では 12 平均律の 1 段が半音に当たる。

## 図にも使える譜面の値

[`std::mark::score`](../../lib/std/mark/score.yu) は Yulang だけで実行できる。次の原稿を
`chord.yu` に保存し、`yulang run chord.yu` で試す。PDF、Python、音声モデルは不要。

~~~text
use std::mark::score::*

my part = read_score(edo=53,"0,4,7 - .")
my chord = part.events[0].tones
say chord[1].step
say chord[1].hz
~~~

結果は 17 段目、約 326.77 Hz。`cells` は休符を含む全マス数で、ここでは 3。
`events` は発音順に並び、和音は一つの発音にまとまる。最初の発音は `start=0` で始まり、
`stop=2` の直前まで続く。単音だけを調べるなら `tune(edo=53,4)` で同じ音を得られる。
`read_drums "X.x."` は打音の位置と強弱を返す。打音は `tones` が空で、`X` のときだけ `accent` が真になる。

動画では `\perform(sound = "reed",part)` として同じ値を演奏できる。
楽器、音量、左右の定位、1 拍あたりのマス数と同期は演奏時に指定する。
文字列で書いた `\play` と `\drum` も内部で同じ譜面の値を作る。
`perform` の既定値は `play` と同じ。`read_drums` の結果を演奏するときは
`\perform(sound = "kick",division=4,read_drums "X.x.")` のように打楽器を選ぶ。

## 8 音から輪唱を作る

[6 秒の輪唱](canon.yu)では、三つの声部が左、中央、右から順に入る。
原稿の冒頭で `canon 3 2 theme` を `canon 3 1 theme` にすると、追いかける間隔が半分になる。
この原稿では `division=1` なので 1 マスが 1 拍。開始位置と全体の長さは譜面から求める。

~~~text
use std::mark::score::*

my theme = melody(root=62,[0,7,3,10,7,14,12,7])
my voices = canon 3 2 theme
say: voices.map: \v -> v.events[0].start
say: voices.map: \v -> v.cells
~~~

開始位置は `[0, 2, 4]`、先頭の休符を含む全マス数は `[8, 10, 12]`。
`canon` は声部ごとに譜面を返すので、`perform` で個別に音色や左右の定位を選べる。

### 速さと向きを変える

[8音のからくり](clockwork.yu)は同じ旋律を 2 マスで 1 拍の譜面にしてから変換する。
左の時計の数字は元の旋律での順番、右の図の縦位置は音の高さを表す。
最初の 2 場面で音の上に表示する数字は、基準音から数えた半音数。

~~~text
my theme = augment 2: melody(root=62,[0,7,3,10,7,14,12,7])
my back = retrograde theme
my slow = augment 2 theme
my fast = diminish 2 theme
my trio = canon 3 4 theme
my finale = canon 3 4: retrograde fast
~~~

| 開始 | 聴きどころ |
|---|---|
| 0 秒 | 1 拍に 1 音。8 拍で時計を 1 周する。 |
| 4 秒 | 逆行。8 番目の音から反時計回りに弾く。 |
| 8 秒 | 拡大。1 音を 2 拍に伸ばす。12 秒から元の速さの声部が追いつく。 |
| 16 秒 | 縮小。18 秒から半拍ずつ弾く声部が入り、両方が同時に終わる。 |
| 20 秒 | 輪唱。4 マスごと、つまり 2 拍ごとに同じ旋律が入る。 |
| 26 秒 | 縮小した旋律を逆行させて輪唱し、30 秒で和音に着地する。 |

和音、タイ、休符、打楽器の強弱も変換できる。`retrograde` は末尾の休符も先頭に移す。
`augment` と `diminish` の倍率は正の整数。`diminish` では全マス数と各発音の開始・終了位置が
倍率で割り切れる必要がある。たとえば 1 マスの音を半分の時間で鳴らすには、
演奏時の `division` を 2 倍にする方法もある。
`canon` の声部数は 1 以上、間隔は 0 マス以上。間隔を 0 にすると全員が同時に始める。

## まず二秒

~~~text
use std::mark::movie::*
use std::mark::drawing::ink

write_movie(bpm=120, hosts=false, manuscript::get())

...

\stage(ink 16 23 53)

\play(edo=53,sync=true,"0 4 7 12 | 0,4,7 - - -")

\drum("kick","X... .... X... ....")

\pop[ド|ミ|ソ|ド|ドミソ]

\hold(4)
~~~

play では空白でマスを区切る。一マスに数を一つ書けば単音、カンマでつなぐと和音になる。ピリオドは休符で、直前の音を伸ばすときはハイフンを置く。縦棒は読みやすくする区切りで時間を取らない。drum は [rhythm](beats.md) と同じく X が強打、x が通常の打音、ピリオドが休み。

一つの区間に書いたパートは同時に始まる。台詞、subtitle、hold などが区間の長さを決める。演奏に足りなければエラーになり、余れば音符を繰り返さずに待つ。離鍵後の余韻は次の区間に残る。動画の末尾では音を短く減衰させる。

| 引数 | 既定値と指定方法 |
|---|---|
| sound | play は "keys"。ほかに "pluck"、"reed"、"bass"、"pad"。drum は第一引数に "kick"、"snare"、"hat" のいずれかを指定する。 |
| division | 一拍あたりのマス数。play は 2、drum は 4。一マスに 1 フレーム以上必要。 |
| gain と pan | 音量は 50、範囲は 0～200。左右は 0 が中央、−100 が左端、100 が右端。打鍵の短い反射音は反対側にも入る。 |
| sync | 既定は false。true のパートは発音ごとに pop や hop を動かす。同時発音は一回にまとめ、強打を優先する。同じ区間の rhythm や listen とは併用しない。 |
| root | play の基準音。既定の 60 は中央のド。MIDI ノート番号 0～127 から選ぶ。69 が 440 Hz。 |
| edo と steps | play の一オクターブの分割数は 1～1200、既定は 12。steps=true で各音を基準音からの段数で直接指定する。合成する音高は 16～16000 Hz。 |

## 12 平均律のミをどう移すか

~~~text
\play(edo=53,"0,4,7 -")
~~~

steps=false では 0 を基準に通常の半音番号で書く。整数を 12 で割った商がオクターブ、余りが次の表の位置になる。負の数でも余りは 0～11 に取る。目標の周波数比を r として、log₂(r) に分割数を掛け、最も近い段を取る。これは固定した基準音に対する一つの選び方で、和音や転調は自動判定しない。

| 半音番号 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 目標の比 | 1 | 16/15 | 9/8 | 6/5 | 5/4 | 4/3 | 45/32 | 3/2 | 8/5 | 5/3 | 9/5 | 15/8 |

12 分割では元の半音番号に戻る。53 分割のとき、12 平均律の 400 セントに一番近いのは 18 段目だが、5/4 に近いのは 17 段目。ソは 3/2 に近い 31 段目になる。[53 平均律の音程表](https://en.xen.wiki/w/53edo)も参照。上の和音は次と同じ音高で鳴る。

~~~text
\play(edo=53,steps=true,"0,17,31 -")
~~~

PAPER BEAT では 16 秒から 12 平均律、19 秒から 53 平均律で同じ譜面を鳴らす。ドの周波数を C、ミを E とすると、ドの第 5 倍音とミの第 4 倍音の差は |5C − 4E|。この例では約 10.38 Hz から約 1.06 Hz に変わる。22 秒からの線はこの差で生じる周期を一秒分示した模式図。和音全体の録音波形ではない。実際の各音の周波数と発音の開始・終了サンプルは timing.json の各区間の notes で読める。既存の WAV の音程は変わらない。

## 立ち絵を選ぶ

[立ち絵の作例](portraits.yu)は [poses/](poses/) の 6 枚を使う。pen は左、bunny は右の話者。各話者の idle、talk、blink がそれぞれ通常、口を開けた顔、目を閉じた顔に当たる。

最初の場面より前に \duo() を書くと、左にペン先の帽子をかぶった書き手、右にヘッドホンのうさぎが立つ。二人とも描画プログラムで動く。台詞と口の動きは声だけに反応し、曲に合わせて体が揺れる。作図の左右それぞれ約 135 ポイント、上から 123～283 ポイントには重要な文字を置かない。

~~~text
\duo()

\portrait(talk = "talk.png",blink = "blink.png",zundamon,"idle.png")
~~~

portrait は右の zundamon か左の shikoku_metan の表示を一人ずつ置き換える。どちらも hosts=true が必要。duo を省くと、指定していない側は従来の丸または四角。表情ごとに同じ寸法の透過 PNG を用意し、原稿からの相対パスで指定する。上限は各 16,777,216 画素。口を開けた顔の talk、目を閉じた顔の blink は省略できる。まばたき中は目を閉じた顔が優先される。--plan だけでは画像を開かない。

立ち絵は自作または使用する動画に利用できる素材を使い、公開・改変・素材の再配布の条件をそれぞれ確認する。音声を使う場合は[クレジットの案内](README.md#音声の利用条件)も参照。
