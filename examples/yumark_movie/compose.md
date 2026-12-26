# 3 音を 5 回弾くと、次の小節は何の音から始まるか

[24 秒の動画](previews/compose.mp4?raw=true) ・ [原稿](compose.yu) ・ [作曲ライブラリ](../../lib/std/mark/compose.yu) ・ [譜面のテスト](../../crates/yu-core/tests/fixtures/movie-compose.yu)

レ・ファ・ラを 8 マスに 5 回置き、3 小節弾く。2 小節目の頭に注目してみよう。
最初の 6 秒は毎回レから、次の 6 秒は前の小節の続きから始まる。

~~~text
use std::mark::compose::*

my k = dorian 62
my motif = degrees k [0,2,4]
my beat = euclid 5 8

my reset = times 3: pattern motif beat
my flow = pattern motif: times 3 beat

say: reset.events.map: \e -> e.tones[0].step
say: flow.events.map: \e -> e.tones[0].step
~~~

| 反復するもの | 1 小節目 | 2 小節目 | 3 小節目 |
|---|---|---|---|
| 完成した小節 `reset` | レ ファ ラ レ ファ | レ ファ ラ レ ファ | レ ファ ラ レ ファ |
| リズム `flow` | レ ファ ラ レ ファ | ラ レ ファ ラ レ | ファ ラ レ ファ ラ |

`pattern` はリズムの打点を一つ通るたびに、音列から次の一音または一和音を取る。
音列を使い切ると先頭に戻る。休符では進まない。すべての時刻と強弱の印は右の譜面から取る。
`euclid 5 8` を `euclid 6 8` に変えると、音列が 1 小節でちょうど 2 周するので両方とも同じ演奏になる。

原稿で英単語を使いたいときは、`use` の直後に自分で演算子を一つ定義できる。
[動画の原稿](compose.yu)もこの書き方を使っている。

~~~text
use std::mark::compose::*
my infix (over) like (*) = pattern

my motif = degrees(dorian 62,[0,2,4])
my beat = euclid 5 8
my reset = times 3: motif over beat
my flow = motif over times 3 beat
~~~

## 伴奏を作る

12 秒からは 3 声が同時に入り、18 秒で 4 声目が加わる。
`arrange` に渡す外側のリストは演奏順、内側は同時に鳴る声部の順。
各区間は一番長い声部が終わるまで続き、短い声部と省略した末尾の声部は残りを休む。
途中の声部を休ませるときは `rest` を置く。

~~~text
use std::mark::compose::*
use std::mark::score::*

my k = dorian 62
my motif = degrees k [0,2,4]
my beat = euclid 5 8
my flow = pattern motif: times 3 beat
my answer = variations 3 every(3,retrograde): pattern motif beat

my roots = [0,3,-1,0]
my changes = spans [8,8,4,4]
my low = roots.map: \i -> i-7
my bass = pattern (degrees k low) changes
my chords = pattern (triads k roots) changes
my pluck = arp [0,2,1,2] chords
my kick = times 3: euclid 3 8

my band = adaptive_all: arrange [[flow,bass,kick],[answer,bass,kick,pluck]]
say: band.map: \s -> s.cells
~~~

結果は `[48,48,48,48]`。分散和音の最初の音は 24 マス目（0 始まり）に入る。
`adaptive_all` は各声部で 1 マスの長さが同じときに使う。打楽器は音高の計算に参加しない。
[音の時計](score.md)には `\clock(band)` と渡す。楽器を分ける場合は図と同じ順で
`\perform(sound = "keys",band[0])` などを並べる。全声部で同じ音色を使うなら `\perform_all` も使える。

## 作曲の道具

`std::mark::compose` の関数は有限の譜面を作る。時間の単位は整数のマス。
`arrange` の結果は `list score`、各フレーズは `std::mark::score` の `score` になる。
演奏前に [53 平均律や和音に合わせた調律](score.md#同じラを弾き直すか伸ばすか)を適用できる。
`retune` と `adaptive_all` は各声部の基準音が一定の 12 平均律の譜面を受け取る。
途中で基準音を変える場合は、例えば `chain [retune 53 a,retune 53 b]` のように各区間を先に調律する。

### 音を選ぶ

| 式 | 結果 |
|---|---|
| `major 60`、`minor 60`、`dorian 62`、`pentatonic 60` | MIDI 番号を基準音とする長音階、自然短音階、ドリア旋法、長調の五音音階。 |
| `mode {root:60,intervals:[0,2,4,6,8,10]}` | 自作の音階。半音単位で 0 から 11 までのうち使う音を、0 から始めて昇順に並べる。 |
| `degrees k [-1,0,2,7]` | 1 マス 1 音。0 が基準音、−1 はその一つ下。7 音の音階なら 7 は 1 オクターブ上。 |
| `triads k [0,3]`、`sevenths k [0,3]` | 指定した各音から音階の音を一つおきに 3 音、4 音と積む。 |
| `voicing k [2,4,7] [0,3]` | 各音からの度数差を指定する。7 音の音階では三和音の最低音を 1 オクターブ上へ移した形。 |
| `arp [0,2,1,2] chords` | 和音のリスト内の順番を 0 から指定して、毎マス 1 音ずつ鳴らす。和音の開始ごとに順番を先頭に戻す。 |

### 打点と長さを変える

| 式 | 結果 |
|---|---|
| `euclid 3 8` | 8 マスに 3 打をできるだけ均等に置く。0、3、6 マス目。打数は 0 から全マス数まで。 |
| `euclid_at 3 8 2` | 打点を 2 マス遅らせ、末尾を越えたら先頭へ回す。負なら逆向き。 |
| `spans [2,-1,1,4]` | 2 マス伸ばし、1 マス休み、1 マス、4 マスと鳴らす。0 は使えない。 |
| `pattern motif beat` | 音高は左の発音列、時刻は右の譜面から取る。右には `read_drums` や別の旋律も使える。 |
| `legato beat` | 先頭の休みを保ち、各音を次の打点まで、最後は譜面の末尾まで伸ばす。 |
| `fit_cells 12 motif` | 全体を 12 マスに伸縮する。すべての開始と終了が整数のマスに乗る長さを選ぶ。3 音と 4 音なら 12 マスの中で重ねられる。 |

### 曲を組み立てる

| 式 | 結果 |
|---|---|
| `rest 4`、`delay 4 motif` | 4 マスの休み、または先頭に 4 マスの休みを加えた譜面。 |
| `chain [a,b,a]` | 末尾の休みを含めて順番につなぐ。音高のある音と打楽器は別の声部に分ける。 |
| `times 3 a` | 同じフレーズを 3 回つなぐ。 |
| `variations 4 every(2,retrograde) a` | 2 回目と 4 回目だけ逆行させる。元の譜面を毎回渡し、変換後の長さでつなぐ。 |
| `arrange [[a],[b,c],[a]]` | 2 声の譜面。第 2 声は中央の区間だけ演奏する。 |

`variations` の第 2 引数は自分で書ける。例えば、繰り返すたびに先頭の休みを 1 マス増やす。

~~~text
use std::mark::compose::*

my later pass part = delay(pass-1,part)
my motif = degrees(pentatonic 60,[0,1,3])
my result = variations 3 later motif
say: result.events.map: \e -> e.start
~~~

出力は `[0,1,2,4,5,6,9,10,11]`。何回目かは 1 から数える。

## 実行する

譜面だけを調べるなら、上のコードを `piece.yu` に保存して `yulang run piece.yu` で実行できる。
[動画の準備](README.md#最初の書き出し)を済ませたら、リポジトリのルートから次のように試す。

~~~sh
target/debug/yulang movie examples/yumark_movie/compose.yu --score -o compose.mp4
~~~

音だけ先に試すには `--plan --score` で `compose.movie/score.wav` を開く。

## 参考にした音楽言語と作曲環境

それぞれの資料で着目した操作と、このライブラリで試せる式を対応させた。
拍の数え方や反復の終わり方には Yulang の譜面のマスと発音列を使っている。

| 資料 | 着目したこと | Yulang での使い方 |
|---|---|---|
| [Sonic Pi のリング](https://sonic-pi.net/tutorial-08.html) | 添字が末尾を越えると先頭に戻る | `pattern` は音列より打点が多いときに音を循環させる。 |
| [SuperCollider の Pbind](https://doc.sccode.org/Classes/Pbind.html) | 別々の属性の列を発音にまとめる | 音高と発音間隔を別々に作り、`pattern motif beat` で合わせる。 |
| [FoxDot の degree と scale](https://foxdotcode.readthedocs.io/en/latest/guides/gettingstarted.html) | 音階と度数の組で音高を指定する | `degrees k [0,2,4]` の `k` を取り替える。 |
| [LilyPond の音階に沿う変換](https://lilypond.org/doc/v2.24/Documentation/notation/changing-multiple-pitches) | 音階の中で度数をずらす | `voicing` では形を保ち、各度数から和音を積み直す。 |
| [Common Music のパターン](https://commonmusic.sourceforge.net/cm/res/doc/cm.html) | 要素を同じ順に循環させる | `arp` で弾く順を循環させ、和音の頭でリセットする。 |
| [Strudel の euclid、euclidRot、euclidLegato](https://strudel.cc/learn/time-modifiers/) | 打点の分配、回転、音の伸ばし方を扱う | `euclid_at` でずらした打点に `legato` を適用する。 |
| [TidalCycles の every](https://tidalcycles.org/docs/reference/conditions/) | 周期と変換を引数に取る | `variations 4 every(2,retrograde) a` で偶数回だけ逆行させる。 |
| [Alda の cram](https://github.com/alda-lang/alda/blob/master/doc/cram-expressions.md) | まとまりを指定した長さに収める | `fit_cells` で音と休みの長さの比を保つ。 |
| [ChucK の time と dur](https://chuck.stanford.edu/doc/language/time.html) | 時刻と経過時間を区別し、時間を明示的に進める | `spans` では長さを足して開始・終了マスを作る。 |
| [Euterpea の音符単位の操作](https://www.euterpea.com/api/euterpea-api/note-level-api) | 音楽を順番につなぐ操作と同時に鳴らす操作を分ける | `chain [a,b]` で直列に、`arrange [[a,b]]` で並列に置く。 |
| [Nyquist の順次実行](https://audionyq.com/nyquist_3.16_manual/part4.html) | 次に移る時刻を論理的な終点で決める | `chain` は末尾の休みまで含めた `cells` で次の入口を決める。 |
| [Csound の i 文](https://csound.com/manual/scoregens/i/) | 区間の先頭を時刻の原点にする | `arrange` は各区間を 0 から作り、組み立てるときに時刻を移す。 |
| [ABC の P: による演奏順](https://abcnotation.com/wiki/abc%3Astandard%3Av2.1) | パートの内容と演奏順を別々に指定する | `arrange [intro,verse,chorus,verse,chorus]` で同じ区間を再利用する。 |
