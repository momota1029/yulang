# 音符を並べ、絵を動かす

## 曲だけを書く

次の 4 行を `trio.yu` に保存しよう。最初の声から 1 拍ずつ遅れて、同じ旋律が左右に広がる。

~~~text
use std::mark::movie::*
use std::mark::score::*
write_audio 120
perform_all(sound = "glass",canon 3 2: melody(root=62,[0,7,3,10,7,14,12,7]))
~~~

~~~sh
yulang wav trio.yu -o trio.wav
~~~

`-o` を省くと原稿と同じ場所に `trio.wav` を作る。ネイティブ版の Yulang だけで
48 kHz、16 ビット、ステレオの WAV を出力できる。Python、FFmpeg、組版用フォントは不要。
ソースからビルドする場合は `cargo build --locked -p yu-core --features syntax --bin yulang` で
`target/debug/yulang` ができる。

`write_audio 120` でテンポを毎分 120 拍に決める。`perform`、`perform_all`、`play`、`drum`
を並べると同時に鳴る。`hold 8` と書くと、その区間の先頭から 8 拍後に次の区間が始まる。
末尾では、休符を含む最も長いパートの終わりまで演奏する。
1 マスは既定で半拍、`drum` は 4 分の 1 拍。`division` で 1 拍の分割数を変えられる。

[8 秒の作例](audio.yu)は初めの 4 秒で鍵盤がコード進行を弾く。続く 4 秒では、
同じ進行を和音に合わせて調律し、自分で作った音色で鳴らす。右に分散和音、中央にキックを重ねる。
`palette.yu` と `retune.yu` は、動画用に書いた原稿から曲だけを聴く例。

~~~sh
yulang wav examples/yumark_movie/audio.yu -o audio.wav
yulang wav examples/yumark_movie/palette.yu -o palette.wav
yulang wav examples/yumark_movie/retune.yu -o retune.wav
~~~

動画原稿の `write_movie` は場面と尺をそのまま使う。打楽器のノイズは Rust 版で毎回同じ波形になり、
動画版とは少し異なる。台詞、録音、外部音源を含む原稿は `yulang movie --score` で書き出す。
現在の `wav` は曲全体をメモリ上で混ぜる。512 MiB の上限で、通常は約 23 分 18 秒、
リバーブ用にもう一組のステレオ音声を持つときは約 11 分 39 秒まで扱える。

### 演奏をエフェクトで書く

[短い原稿](sprout.yu) では、最初にソを 2 マス伸ばし、ミ・ドの譜面を差し込む。
後半はレ、休符、ド・ミ・ソの和音で合計 8 マス。ここでは `division=1` なので 1 マスが 1 拍になる。

~~~text
use std::mark::music::*
use std::mark::score::*
use std::mark::movie::*

my riff = read_score("4 0")
my song() =
    note 7 2
    phrase riff
    note 2 1
    pause 1
    phrase: read_score("0,4,7 -")

my part = transcribe: song()
write_audio 100
perform(division=1,sound="tines",part)
~~~

| 呼び出し | 送る内容 |
| --- | --- |
| `note 7 2` | 中央のドから 7 半音上の音を 2 マス。高さは `tune(7)` と同じ |
| `pause 1` | 1 マスの休符 |
| `phrase riff` | 手持ちの `score`。和音、強弱、調律済みの周波数、前後の休符も保つ |

曲を関数にすると、呼び出す場所で演奏の受け取り方を決められる。
`transcribe: song()` は演奏を順につないで一つの `score` を返す。
これを `track`、`perform`、`piano_roll` などに渡せる。
音符と休符は正のマス数で指定する。空の演奏と、音高のある声部に打楽器を直列につなぐ指定には診断が出る。

[音の庭](previews/garden.mp4?raw=true) では、同じ 4 小節を五線譜に書き、花に見立て、音にする。
[原稿](garden.yu) の `note 7 2` を `note 2 2` に変えると、最初の音と符頭が下がり、茎も短くなる。
この作例の五線譜は 4 分の 4 拍子、4 小節、C4〜C5 の白鍵を使う。
小節をまたがない四分音符・二分音符、四分休符、最大 3 音の和音を描く。

~~~text
my count(total:int, piece:score) = total+piece.cells
my cells = fold_music 0 count: song()
~~~

`fold_music` は初期値、受け取り方を決める関数、演奏を受け取る。
`note`、`pause`、`phrase` の呼び出しごとに、直前の値と今回の譜面を関数に渡し、最後の値を返す。
`phrase` に和音が何個あっても関数は 1 回呼ばれる。各譜面の開始位置は 0 から数える。
「音の庭」では経過したマス数と花の列を持ち、受け取った音の高さから茎の長さを、音の長さから花の大きさを決めている。
`transcribe` と `fold_music` で 1 回ずつ呼ぶと `song()` も 2 回走る。抽選などの結果を共有したいときは、
一度 `transcribe` で受け取り、その譜面を `phrase` で送り直す。

演奏の一部をまとめて変形し、外側の演奏に返すには `replay` を使う。
次の例では、先にソを鳴らし、ミ・ドを逆順にしてド・ミを続ける。
外側の `fold_music` からは逆順にした部分が一つの譜面として見える。

~~~text
my answer = transcribe:
    note 7 2
    replay retrograde:
        note 4 1
        note 0 1
~~~

[6 秒の問いと答え](reply.yu) は、`replay retrograde: question()` で曲の前半を逆から弾き、
全体を左から右へ動かしながらこだまと余韻を重ねる。末尾の `mod test` で音順、声部数、長さを検査する。

~~~sh
yulang test examples/yumark_movie/sprout.yu
yulang wav examples/yumark_movie/sprout.yu -o sprout.wav
yulang test examples/yumark_movie/reply.yu
yulang wav examples/yumark_movie/reply.yu -o reply.wav
yulang run -o garden.pdf examples/yumark_movie/garden.yu
yulang movie examples/yumark_movie/garden.yu --score -o garden.mp4
~~~

### 即興を自分の関数で採点する

[聴き比べの動画](previews/improv.mp4?raw=true) では、紫の線が候補、金色の線が選んだ旋律を示す。
最初の 2 回は、低いドから高いドまでの間に 3 音を挟む。各音の候補がレ・ミ・ソ・ラなので、全部で 64 通りある。

~~~text
use std::mark::improv::*
use std::mark::music::*
use std::mark::score::*
use std::mark::movie::*

my solo n =
    note 0 1
    for _ in 0..<n:
        note (choose [2,4,7,9]) 1
    note 12 2
    pause 2

my jumps(part:score) =
    my steps = part.events.map: \e -> e.tones[0].step
    my $total = 0
    for i in 1..<builtin::length steps:
        my gap = steps[i]-steps[i-1]
        &total += gap*gap
    $total
my close part = 0-jumps(part)
my short = all_takes 64: solo 3
write_audio 100
perform(sound="tines",best_by close short)
~~~

`jumps` は隣り合う音の半音差を二乗して足す。最後の行の `close` を `jumps` に変えて聴いてみよう。
`best_by` は各譜面を一度ずつ採点し、最高点の譜面を返す。同点なら先に出た方を選ぶ。
`close` は符号を反転させるので、二乗和が最小の譜面を選べる。

| 動画の開始 | 候補 | 選ぶ基準 | 二乗和 |
| ---: | --- | --- | ---: |
| 0 秒 | 全 64 通り | 小さく進む | 38 |
| 2.4 秒 | 同じ 64 通り | 大きく跳ぶ | 230 |
| 4.8 秒 | 12 テイク | 小さく進む | 90 |
| 9.6 秒 | 同じ 12 テイク | 大きく跳ぶ | 382 |

[動画原稿](improv.yu) の後半では、間に挟む音を 11 音に増やす。全 4,194,304 通りから
`my long = takes 62 12: solo 11` で 12 回だけ演奏する。62 は乱数の種で、同じ種から同じ順序で候補を取り出せる。
同じ候補を別の基準で採点するには、`best_by close long` と `best_by jumps long` のようにリストを共有する。

| 呼び出し | 結果 |
| --- | --- |
| `all_takes 64: solo 3` | 候補の記述順にすべて探索した譜面のリスト。64 は上限で、超えたら診断が出る |
| `takes 62 12: solo 11` | 乱数列を引き継いで作った 12 枚の譜面。重複する場合もある |
| `seeded 62: solo 11` | 上のリストの最初の譜面 |
| `improvise: solo 11` | 現在時刻から種を決めて作った譜面 1 枚 |

`choose` は空でないリストから一つの値を選ぶ。同じ値が複数あるときも位置ごとに選ぶ。
`phrase: choose [riff,answer]` でフレーズを丸ごと選んでもよい。
試行ごとに同じ条件で比べるには、表示やファイル出力を選択後に置き、選んだ譜面を図と音に共用する。

[16 音の即興](solo.yu) は実行時に `fresh_seed()` で決めた数字を表示する。
気に入ったら、表示された数字を 62 の代わりに渡す。種は 1〜2,147,483,646 の整数。
時計を使う `fresh_seed()` と `improvise` はネイティブ CLI で使える。

~~~sh
yulang wav examples/yumark_movie/solo.yu -o solo.wav
yulang play examples/yumark_movie/solo.yu -- 62
yulang wav examples/yumark_movie/solo.yu -o saved.wav -- 62
yulang movie examples/yumark_movie/improv.yu --score -o improv.mp4
~~~

### 二人で交互に即興する

[鍵盤と木琴の動画](previews/dialogue.mp4?raw=true) ・ [音だけの原稿](trade.yu) ・ [動画原稿](dialogue.yu)

一人が弾き終えたら、そのフレーズを丸ごともう一人に渡そう。
鍵盤は相手の最後の 2 音を逆順に、木琴は同じ順に弾く。それぞれ、残りの 2 音を自分の候補から選ぶ。

~~~text
use std::mark::music::*
use std::mark::score::*
use std::mark::improv::*
use std::mark::performance::*
use std::mark::movie::*

my theme = read_score("0 4 7 9")
my amber = [read_score("4 9"),read_score("9 7"),read_score("7 4"),read_score("4 7")]
my mint = [read_score("12 9"),read_score("2 0"),read_score("2 4"),read_score("4 2")]

my mirror(heard:score) =
    note heard.events[3].tones[0].step 1
    note heard.events[2].tones[0].step 1
    phrase: choose amber

my follow(heard:score) =
    note heard.events[2].tones[0].step 1
    note heard.events[3].tones[0].step 1
    phrase: choose mint

my piano p = track(division=1,gain=67,pan=-40,"keys",p)
my marimba p = track(division=1,gain=65,pan=40,"wood",p)
my lines = turns 55: trade 4 mirror follow theme

write_audio 100
conduct: alternate piano marimba lines
~~~

`trade 4 mirror follow theme` は鍵盤と木琴の順で 4 往復する。鍵盤の初回は `theme` をそのまま弾く。
最初に呼ばれる関数は木琴の `follow` で、その返事が次の鍵盤の `mirror` に届く。
動画では、借りた 2 音に相手の色が残る。黄色が鍵盤、緑が木琴。

| 開始 | 鍵盤 | 木琴 |
| ---: | --- | --- |
| 0 秒 | ド ミ ソ ラ | ソ ラ 高ド ラ |
| 4.8 秒 | ラ 高ド ラ ソ | ラ ソ ミ レ |
| 9.6 秒 | レ ミ ソ ミ | ソ ミ レ ミ |
| 14.4 秒 | ミ レ ミ ソ | ミ ソ レ ド |

`turns 55` の 55 は二人で共有する乱数の種。同じ種で 8 枚の譜面を再現できる。
`alternate` は偶数番目の譜面に最初の演奏関数、奇数番目に次の関数を使い、順につなぐ。番号は 0 から数える。
音色を入れ替えるには最後を `conduct: alternate marimba piano lines` に替える。

この例の 2 関数は 4 音の単旋律を前提にしている。別の長さや和音にも答えたいときは、
たとえば両方を `my mirror heard = phrase: retrograde heard` と `my follow heard = phrase heard` に替えられる。
返事の中で `note` や `phrase` を何回使っても、次の人が受け取るのは 1 枚の譜面。
無音で返すなら `pause 2` のように休む長さを決める。往復するたびに返事の長さが変わってもよい。

~~~sh
yulang play examples/yumark_movie/trade.yu
yulang wav examples/yumark_movie/trade.yu -o trade.wav
yulang movie examples/yumark_movie/dialogue.yu --score -o dialogue.mp4
~~~

### 伴奏との響きでテイクを選ぶ

[音だけの作例](duet.yu) では、同じ 12 テイクを二つの伴奏に合わせてみる。

~~~text
my pool = takes 62 12: solo()
my major = smooth "C - F - G - C -"
my minor = smooth "Am - Dm - Em - Am -"
my pick backing = best_by (consonance backing) pool
~~~

`pick major` で選ばれるのは 3 番の「ミ レ ミ ファ ソ レ ラ ド」、
`pick minor` では 11 番の「ミ ド ラ レ ソ ド ミ レ」。
[動画](previews/resonance.mp4?raw=true)の右上は旋律全体の点、下の棒は各音とそのときの伴奏の点を示す。

| 開始 | 伴奏 | テイク | 調律 | 響き |
| ---: | --- | ---: | --- | ---: |
| 0 秒 | C → F → G → C | 3 | 12 平均律 | 0.756 |
| 4 秒 | Am → Dm → Em → Am | 11 | 12 平均律 | 0.787 |
| 8 秒 | 同上 | 11 | 53 平均律 | 0.805 |
| 12 秒 | 同上 | 11 | 適応調律 | 0.877 |

[動画原稿](resonance.yu) は 4 秒から同じ旋律を保ち、8 秒で伴奏と旋律を `retune 53` に、
12 秒で元の 2 声部をまとめて `adaptive_all` に渡す。最後の「レ」に注目すると、53 平均律では
全体の点が上がっても、この音の点は 0.361 から 0.210 に下がる。

`std::mark::improv` の `consonance backing line` は、同じマスを単位にした譜面 2 枚を受け取る。
伴奏が三和音なら旋律の 1 音につき 3 組。重なるマス数を重みとして、すべての組の点を平均する。
音を伸ばす途中で和音が変われば、その前後を別々に数える。休符と打楽器は数えず、重なる音がなければ 0 を返す。
1 拍の分割数が異なる演奏は `parts: parallel [left,right]` でマスをそろえられる。

標準の採点関数は `std::mark::score` の `ratio_fit`。調律後の周波数比を 1 オクターブ内に移し、
1:1、6:5、5:4、4:3、3:2、8:5、5:3 とオクターブのうち最も近い比で 1 点、25 セントずれると 0.5 点になる。
この基準は一例なので、好みに応じて `consonance_by` に渡す関数を変えよう。

たとえば `duet.yu` の `my pick` を次の 3 行に替えると、コードに含まれる音を優先できる。
両方とも同じ基準音から半音単位で書いた譜面を使い、オクターブ違いも同じ音に数える。

~~~text
my chord_tone(base:pitch, lead:pitch) =
    if builtin::int_mod(lead.step-base.step,12) == 0: 1 else: 0
my pick backing = best_by (consonance_by chord_tone backing) pool
~~~

適応調律後の響きで選ぶには、代わりに `my pick` を次のように書き換える。
候補ごとに伴奏と一緒に調律してから採点する。

~~~text
my rate backing line =
    my pair = adaptive_all [backing,line]
    consonance pair[0] pair[1]
my pick backing = best_by (rate backing) pool
~~~

採点と同じ調律で演奏するため、`duet.yu` の末尾の 2 行を次のように替える。

~~~text
my perform_best backing =
    my pair = adaptive_all [backing,pick backing]
    play_pair pair[0] pair[1]

write_audio 120
conduct: sequence [perform_best major,perform_best minor]
~~~

~~~sh
yulang wav examples/yumark_movie/duet.yu -o duet.wav
yulang movie examples/yumark_movie/resonance.yu --score -o resonance.mp4
~~~

### 旋律に伴奏を付ける

今度は旋律を決めて、コードを選んでみよう。[音だけの作例](accompany.yu) は同じ 8 音を 2 回弾く。
次の `2` は 1 コードの長さをマスで表す。1 回目は 2 マスごとに候補から選び、2 回目は最後の 2 区間を自分で指定する。

~~~text
use std::mark::score::*
use std::mark::improv::*

my theme = read_score("16 19 17 21 | 16 19 21 19")
my palette = ["C","F","G","Dm","Em","Am"]
my free = harmonize(2,palette,theme)
my ending = harmonize(plan="? ? G C",2,palette,theme)
~~~

`free` と `ending` はどちらも旋律と同じ長さの譜面なので、そのまま `track` に渡せる。
コード名を表示したいときは `chord_chart` を使う。`.names` が 1 区間 1 個の記号、`.part` が伴奏譜になる。

~~~text
my chart = chord_chart(plan="? - G7/B Am7",2,palette,theme)
say chart.names
~~~

[動画](previews/answer.mp4?raw=true) では、上段に入力、下段に選んだコード、間に旋律を描く。
[動画原稿](answer.yu) は同じ `chart` から図と演奏を作る。

| 開始 | 入力 | 伴奏 | 聴きどころ |
| ---: | --- | --- | --- |
| 0 秒 | `. . . .` | 休符 | 旋律だけ |
| 4 秒 | `? ? ? ?` | `C F C C` | 2 音ずつに分けて選ぶ |
| 8 秒 | `? ? G C` | `C F G C` | 終わりの G → C を指定する |
| 12 秒 | `? - G7/B Am7` | `Am - G7/B Am7` | 前半の 4 音に合う和音を一つ選び、次の最低音をシにする |

`?` の区間では、[伴奏との響き](#伴奏との響きでテイクを選ぶ)を `consonance` で採点し、最高点のコードを選ぶ。
最高点との差が 10⁻¹² 未満なら同点とし、先に書いた方を使う。
たとえば「ファ・ラ」には F も Dm も同じ点が付く。候補の Dm を F より前に移してみよう。
`-` で伸ばす分もまとめて採点するので、
`? ?` を `? -` に替えると、最初の和音そのものが変わることがある。
音高のある音が一つも重ならない `?` は休符になる。コード名を直接書けば、旋律が休んでいても鳴らせる。
候補にない名前や `G7/B` のような低音の指定も使える。コードを決めた後に `smooth` で転回形を選ぶ。

`plan` の区切りには空白と `|` が使える。最後の区間が短くても 1 区間に数え、伴奏は旋律の末尾で切る。
候補にはコード名を一つ以上、各要素に一つずつ書く。`plan` を省くと全区間が `?` になる。

~~~sh
yulang wav examples/yumark_movie/accompany.yu -o accompany.wav
yulang movie examples/yumark_movie/answer.yu --score -o answer.mp4
~~~

### こだまと余韻を重ねる

[鈴の音を聴き比べる](previews/rooms.mp4?raw=true) ・ [原稿](rooms.yu)

| 開始 | 演奏 | 譜面 |
| ---: | --- | --- |
| 0 秒 | `dry` | 鈴が 1 声 |
| 3 秒 | `reverb 35 dry` | 1 声のまま。休符に響きが残る |
| 6 秒 | `echo 2 3 dry` | 2 マスずつ遅れて 3 声が加わる |
| 10.5 秒 | `reverb 35: echo 2 3 dry` | 4 声が同じ部屋で響く |

~~~text
use std::mark::movie::*
use std::mark::performance::*
use std::mark::score::*

my bell = track("tines",read_score("7 14 . 16 - 9 . 12 . . . ."))
my song = reverb 35: echo 2 3 bell
write_audio 120
conduct song
~~~

`echo 間隔 回数 演奏` の間隔はその演奏のマス数で指定する。1 マス以上、回数は 0 以上。
返ってくるたびに音量は前の 60% になる。元の演奏が 12 マスなら、最後の声は原音の 6 マス後に始まり、
全体で 18 マスになる。合奏を渡すと、全声部がひとまとまりで返ってくる。
`parts song` で声部ごとの譜面を取り出せる。`\piano_roll(song)` には演奏をそのまま渡せる。

`echo 2 3: mark "鈴" bell` と書くと、`\on("鈴")` は原音と各こだまの頭、`\hits("鈴")` は
それぞれの発音に反応する。同じフレームに重なる発音は一度だけ光る。
`mark "鈴": echo 2 3 bell` と書けば、`\on("鈴")` は全体の頭で一度だけ反応する。
音色、音量、定位の変化も各声の開始位置に合わせて動く。テンポは全声で共有する。
最後のこだままで同じテンポ変化に含めるには `tempo (ramp 9 80 120): echo 2 3 bell` と書く。

`reverb 35` は原音を残し、音量と定位を反映した音の 35% を残響用に送る。
指定は 0〜100 の整数で、0 で解除できる。`parallel [reverb 35 bell, bass line]` なら鈴だけにかかる。
譜面、印、打点、曲の長さは変わらない。余韻は次の区間に続き、曲末で切れる。
最後まで響きを聴くには、上の例の末尾のように休符を足す。

声部を `track` や `keys` で作ると、音量の倍率と残響の初期値が入る。
`voice` レコードを直接組み立てている原稿では、`level:1.0,send:0` をフィールドに加える。

~~~sh
yulang wav examples/yumark_movie/rooms.yu -o rooms.wav
yulang movie examples/yumark_movie/rooms.yu --score -o rooms.mp4
~~~

## 演奏を組み立てて聴く

[band.yu](band.yu) を開き、次のコマンドで繰り返し聴いてみよう。音色を変えるなら
`morph 8 soft bright` の 8 を 2 に、最後の調を変えるなら `band c` を `band f` に書き換えて保存する。

~~~sh
yulang play examples/yumark_movie/band.yu --watch
~~~

最初の再生が始まると、指定したファイルの内容が変わるたびにプログラムを再実行する。
準備ができた版は次の周回から鳴る。型エラーなどで演奏が作れないときは前の版を続ける。
読み込んだ別ファイルだけを編集しても再実行されない。ファイル書き込みなどの副作用も毎回実行されるので、
信頼できる原稿を使う。終了は Ctrl+C。`--watch` を省くと 1 回だけ再生する。

スピーカーを使う CLI は `cargo build --locked -p yu-core --features playback --bin yulang` で作れる。
Linux ではビルド時に ALSA 開発ファイルと pkg-config、再生時に既定の音声出力が必要。
`window` 機能には `playback` が含まれる。WAV への書き出しは `syntax` だけのビルドでも使える。

曲の骨格を抜き出すと次のようになる。

~~~text
use std::mark::compose::*
use std::mark::performance::*
use std::mark::movie::*

my ii_v_i = [m7 2,dom7 7,maj7 0]
my band key =
    parallel [
        keys: progression key ii_v_i,
        bass: roots key ii_v_i,
        drums: euclid 3 8
    ]

my song = sequence [band c, band f, band g]
write_audio 120
conduct song
~~~

`keys`、`bass`、`drums` は鍵盤、ベース、キックの演奏を返す。音量や定位を選ぶときは
`track(gain=40,pan=25,"pluck",part)` と書く。どれも既定で 1 拍 2 マス。
`roots key ii_v_i` は転回前の各コードの先頭音を 1 オクターブ下げた譜面になる。

`parallel` は同時に始めて最長のパートを待ち、`sequence` は順番に並べる。どちらもさらに組み合わせられる。
この例では 3 マスの鍵盤とベースが止まったあとも、8 マスのキックの区間は続く。
各区間が 4 拍で、全体は 12 拍。異なる拍の分割数は最小公倍数にそろえる。
動画ではその分割数でも各マスに少なくとも 1 フレームが必要になる。

演奏の組み立てだけでは音は出ない。`conduct song` で演奏を出力する。
`parts song` は休符で長さをそろえた各声部の譜面を返す。
[動画原稿](morph.yu) では同じ値を `\piano_roll(song)` と `\conduct(song)` に渡す。

### 伸ばしたまま音色を変える

[8 秒の動画](previews/morph.mp4?raw=true)で、最初の和音が少しずつ明るくなり、4 秒の境目で元に戻るのを聴いてみよう。

~~~text
my bar = track(division=1,gain=36,morph 8 flute bright,held)
my song = sequence [bar,bar]
~~~

`morph` は正の整数の拍数と、`harmonics` から作った二つの音色を受け取る。
両方の波形を同じ音高と時刻で鳴らし、指定した拍数をかけて混ぜる比率を直線的に変える。
休符も時間に数える。音符を弾き直しても変化は続き、同じ演奏を置き直すと最初の音色から始まる。
`perform`、`perform_all`、`play` の `sound` にも渡せる。

### 音量・左右の位置・テンポを動かす

[8 拍で左から右へ](previews/breeze.mp4?raw=true)をヘッドホンで聴いてみよう。
[breeze.yu](breeze.yu) の和音は、左から近づき、中央でいちばん大きくなり、右へ遠ざかる。
中央で鳴るベルは和音と一緒に加速する。

~~~text
my swell = curve 8: \t -> 12.0 + 208.0*t*(1.0-t)
my moving = pan (ramp 8 (-90) 90): gain swell wind
my band = tempo (ramp 8 80 140): parallel [moving,bells]
my song = sequence [band,band]
~~~

すべて `std::mark::performance` で作る演奏の値。変化を付ける場所で結果が変わる。

- `tempo (ramp 8 80 140)` を各区間に付けると、2 回目も 80 BPM から始まる。
- `tempo (ramp 16 80 140): sequence [band,band]` なら、全体を通して加速する。
- `parallel` は全員が一つの時計に従う。複数のパートにテンポを指定すると診断が出る。
  合奏にまとめてから `tempo` を一度かけるとよい。指定のない区間では原稿の BPM を使う。

| 関数 | 値の範囲 | 変わるもの |
| --- | --- | --- |
| `gain` | 0〜200 | 0 で無音、100 で等倍 |
| `pan` | −100〜100 | 左端から中央の 0 を通って右端まで |
| `tempo` | 1〜600 | 1 分あたりの拍数 |

`ramp 拍数 始値 終値` は整数で指定し、拍に沿って直線的に変える。
`curve 拍数 関数` は 0.0 から 1.0 までの進み具合を受け取って値を返す。
上の式では 0 拍目、4 拍目、8 拍目の音量がそれぞれ 12、64、12 になる。
Yulang が両端を含めて 1/8 拍ごとに関数を評価する。合成時には点の間も補間するので、伸ばした音にも使える。

どちらも拍数は正の整数。短い変化は終値を保ち、長い変化は区間の終わりで切れる。
先頭の休符も拍数に含む。各指定は演奏に含まれる全声部の値を置き換える。
声部の音量差を残したいときは、個別に `gain` をかけてから重ねる。

~~~sh
yulang play examples/yumark_movie/breeze.yu --watch
yulang wav examples/yumark_movie/breeze.yu -o breeze.wav
~~~

### 演奏に名前を付けて映像から呼ぶ

[4 秒のベル](previews/echo.mp4?raw=true)では、回数が表示されてから半拍遅れてベルが鳴る。
[echo.yu](echo.yu) では、同じ「ベル」を二度参照している。回数の表示は `\on`、
光と波紋は `\hits` で指定する。譜面の最初の `.` を `12` に変えると、回数の表示と同時に光る。

[音に、名前を。](previews/labels.mp4?raw=true)では、サビが戻ると右上の番号が変わる。
左下の波紋はキック、右下の光はベルに合わせて出る。
[原稿](labels.yu)のキックの `x` を一つ `.` に変えてみよう。音と波紋が一つずつ、サビの両方から消える。

~~~text
my kick = mark "キック": drums: read_drums "X...x..x | X...x.x."
my band = mark "サビ": tempo (ramp 8 80 140): parallel [wind,kick,bells]
my song = sequence [band,band]
~~~

`std::mark::performance` の `mark` は演奏を受け取って、名前を付けた演奏を返す。
同じ区間内なら、`std::mark::movie` の `\conduct` の前後どちらからもその名前を参照できる。
`performance` のレコードを直接作っている場合は、印の初期値として `marks:[]` を加える。

~~~text
\on("サビ"):
    \pop(x=548,y=35,size=19)[01 / 02|02 / 02]

\conduct(song)

\hits("キック"):
    \ripple(x=160,y=270,width=4,43)
~~~

| 命令 | タイミング |
| --- | --- |
| `\on("サビ")` | 名前を付けた演奏を置くたびに、その先頭。休符で始まっても反応する |
| `\hits("キック")` | その演奏の各発音。休符と伸ばしている途中では反応しない |

同時に鳴る和音は一回。同じ名前の複数の発音が同じフレームなら一回にまとめ、強い打点を優先する。
ブロックには `\pop`、`\ripple`、`\burst`、`\hop`、`\pulse`、`\shake`、`\hit_sound` を複数書ける。
外部音声の `\hit_sound` を使うときは動画用の書き出しが必要になる。
`\hold` や台詞などで区間が終わると名前の範囲も終わる。名前を間違えると、その区間で使える名前が表示される。

緑の玉は、伸ばしている和音と一緒に移動する。`sweep` と `swell` を音と絵の両方に渡している。

~~~text
my sweep = ramp 8 (-100) 100
my swell = curve 8: \t -> 16.0+208.0*t*(1.0-t)
my wind = mark "風": pan sweep: gain swell: track(division=1,"pipe",held)
~~~

~~~text
\orb(y=146,width=230,radius=55,"風",sweep,swell)
~~~

`\orb` は指定した演奏の間だけ玉を描く。左右の位置は −100〜100 で、中央から左右に最大 `width` ポイント動く。
大きさは 0〜200 で、100 のとき半径が `radius` ポイントになる。各回の先頭から曲線をたどり、テンポの変化にも従う。

~~~sh
yulang movie examples/yumark_movie/labels.yu --score -o labels.mp4
yulang wav examples/yumark_movie/labels.yu -o labels.wav
~~~

### 曲をテストする

[band.yu](band.yu) で `yulang test examples/yumark_movie/band.yu` を実行すると、音を鳴らさずに曲の長さと音高を検査できる。

~~~text
mod test:
    my length = 32.0 assert_eq beats song
    my bass_range = highest_hz(roots c ii_v_i) within (195.0,197.0)
    my silence = nil assert_eq highest_hz(rest 4)
~~~

`beats` は端数を含む拍数を返す。`highest_hz` は調律後の最高音の周波数を `just` で包み、
休符だけの譜面や打楽器には `nil` を返す。`within` はこの作例で定義した両端を含む範囲の検査。

## 譜面を描いて、そのまま演奏する

[この原稿](score_view.yu)は最初の 2 秒で旋律を鳴らし、次の 3 秒で同じ旋律を 3 声の輪唱にする。
使うのは `std::mark::score` の譜面と `std::mark::movie` の描画・演奏関数。

~~~text
use std::mark::movie::*
use std::mark::score::*

my theme = melody(root=62,[0,7,3,10,7,14,12,7])
my voices = canon 3 2 theme

write_movie(bpm=120,hosts=false,manuscript::get())

...

\scene:
    \piano_roll(theme)

\perform(theme)

\scene:
    \clock(voices)

\perform_all(voices)
~~~

~~~sh
target/debug/yulang movie examples/yumark_movie/score_view.yu --score -o score_view.mp4
~~~

まず `canon 3 2 theme` を `canon 3 1 theme` に変えてみよう。
声部が入る間隔は半拍になり、図の横幅と演奏の終了位置が変わる。動画全体は 4.5 秒になる。
この例では `division` が既定の 2 なので、1 マスが半拍に当たる。

| 関数 | 引数と動作 |
|---|---|
| `piano_roll` | 譜面または譜面のリストを受け取り、横に時間、縦に基準音からの段数を取る。音を伸ばすと棒が長くなり、和音は同時に光る。 |
| `clock` | 同じ引数で、左に各声部の時計、右に各声部の譜面を並べる。声部ごとに最初の発音が 12 時の位置。 |
| `perform` | 一つの譜面を演奏する。声部ごとに楽器や定位を指定するには、図の上から順に同じ場面に並べる。 |
| `perform_all` | 譜面のリストを同時に演奏する。`sound`、`division`、`gain`、`sync` は `perform` と共通。`spread` は左右の広がりで 0～100、既定は 50。1 声なら中央。 |

図は `\scene:` の中に一つ置き、描いた譜面と同じ値を演奏する。声部の数、各声部のマス数と発音区間が対応している必要がある。
音を鳴らさない区間では図だけが残る。`play` や `drum` の伴奏は図の声部に含めない。
表題は `\clock(title = "追いかけっこ",voices)` で変更できる。`colors` に `ink` のリストを渡すと上の声部から順に色を使い、最後の色の次は先頭に戻る。
図は値として保存できる。`my fig = piano_roll(theme)` とした場合、原稿には `\fig`、静止画だけを使う場合は `fig.art` を利用する。

### 区間の長さ

`perform` または `perform_all` のあとに尺の指定がないまま次の紙面や原稿末尾に達すると、
同時に始まった全パートのうち、末尾の休符も含めて最も長いものが区間の長さになる。
自作の図や `stage` でも同じように働く。`hold` や台詞で区切るとその指定が優先され、
区間に収まらないパートがあればエラーになる。`play` と `drum` だけで作った区間には従来どおり尺を指定する。

## 曲だけを書き出す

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

[音列とリズムを組み合わせる](compose.md)には `std::mark::compose` を使う。
`pattern` や `chain` が返す譜面にも、以下の調律や時間の変換を適用できる。

## 音色を作って描く

[15 秒の聴き比べ](previews/timbre.mp4?raw=true) ・ [原稿](timbre.yu) ・ [音色の関数](../../lib/std/mark/timbre.yu) ・ [波形のテスト](../../crates/yu-core/tests/fixtures/movie-timbre.yu)

同じドと和音を 3 秒ずつ鳴らす。最初は基音だけ。3 秒で倍音を加え、6 秒で音の出だしを
柔らかくし、9 秒で同じ音を少しずつずらして重ねる。最後は倍音を増やして減衰を速める。

~~~text
use std::mark::movie::*
use std::mark::score::*

my part = read_score("0 - . 0,7,16 - - - .")
my flute = harmonics [1.0,0.12,0.04]
my soft = envelope 0.08 0.3 flute
my dreamy = chorus 3 soft

write_movie(bpm=80,hosts=false,manuscript::get())

...

\scene:
    \timbre_view(title = "三つの音を重ねる",dreamy)

\perform(sound=dreamy,gain=28,part)
~~~

`flute` の 0.12 を 0.6 にすると、2 番目の棒が伸びて波の形と音が一緒に変わる。
最初の 1.0 が基音の振幅、次の値が 2 倍の周波数、その次が 3 倍の周波数の成分を表す。
途中の倍音を抜くにはその位置を 0.0 にする。

| 式 | 働き |
|---|---|
| `harmonics [1.0,0.12,0.04]` | `timbre` 型の音色を作る。振幅は 1〜64 個、各 0〜1 で、少なくとも一つは正。 |
| `envelope 0.08 0.3 flute` | 立ち上がりを 0.08 秒、離鍵後の余韻を 0.3 秒にする。各 0〜5 秒、初期値は 0.01 秒と 0.15 秒。 |
| `decay 2.5 flute` | 鳴っている間の減衰率を設定する。毎秒 0〜100、初期値は 0.65。0 なら持続し、正の値なら高い倍音ほど速く減衰する。 |
| `chorus 3 soft` | 1 音に重ねる声の数を 1〜9 で指定する。初期値は 1。2 声以上では −6〜+6 セントに等間隔で並べ、平均する。3 声なら中央の音も残る。 |
| `wave_cycle flute` | 1 周期の原波形を、始点と終点を含む 257 個の数値で返す。最大絶対値は 1。 |
| `timbre_view(dreamy)` | 原波形と倍音の振幅、時間設定、声数を一つの図にする。 |

`envelope`、`decay`、`chorus` は設定を替えた新しい音色を返す。`soft` を作った後も `flute` は元のまま。
`my gentle = envelope 0.08 0.3` と置くと、好きな音色に `gentle` をかけられる。
数値を計算するだけなら `use std::mark::timbre::*` と書ける。動画では `std::mark::movie` からも使える。

原波形は時間変化や声の重なりを加える前の波形。`soft` と `dreamy` は同じ原波形を持ち、
実際の音では揺れ方が変わる。書き出しでは各声の高さに合わせて 23,040 Hz 以上の倍音を除く。
`chorus` は譜面の音符を増やさないので、`retune 53` や `adaptive` の結果と発音位置をそのまま使える。

### 名前で選べる 16 音色

[40 秒の試聴](previews/palette.mp3?raw=true) ・ [16 音色の原稿](palette.yu)

`perform`、`perform_all`、`play` の `sound` には音色の値と名前のどちらも指定できる。
例えば `\perform(sound = "glass",part)` でガラスの鐘を鳴らす。音色を省くと `keys`。
打楽器は `read_drums` の譜面を `perform` に渡すか、`drum` の第 1 引数に名前を置く。

| 試聴位置 | 順に鳴る音色 |
|---|---|
| 0 秒 | `keys` 鍵盤、`pluck` 撥弦、`bass` ベース、`pad` 柔らかな持続音、`reed` リード |
| 12.5 秒 | `kick` キック、`snare` スネア、`hat` ハイハット |
| 20 秒 | `pure` 正弦波、`pipe` 木管風、`organ` オルガン風、`pulse` 矩形波風 |
| 30 秒 | `tines` エレピ風、`glass` ガラスの鐘、`wood` 木琴風、`strings` 弦合奏風 |

試聴は 1 音色 2.5 秒。楽器名は合成した音のイメージを示す。
`timbre_view` と音色の変換関数は `harmonics` から作る値に使う。文字列の名前は書き出し時に検査する。

## 同じラを弾き直すか、伸ばすか

[16 秒の聴き比べ](previews/retune.mp4?raw=true)では、ファ・ラ・ドからレ・ファ・ラへ移る。
オレンジの線がラを表す。[原稿](retune.yu)の表題に出る周波数は演奏に使った譜面から取った。

| 開始 | 調律と弾き方 | 最初のラ | 次のラ |
|---|---|---:|---:|
| 0 秒 | 12 平均律 | 440.00 Hz | 440.00 Hz |
| 4 秒 | 53 平均律 | 435.71 Hz | 435.71 Hz |
| 8 秒 | 和音に合わせて弾き直す | 436.54 Hz | 440.50 Hz |
| 12 秒 | 和音が変わってもラを伸ばす | 436.54 Hz | 436.54 Hz |

一つの譜面に和音を書く場合は、元の譜面に関数を適用するだけで聴き比べられる。

~~~text
use std::mark::score::*

my original = read_score("5,9,12 - | 2,5,9 -")
my equal = retune 53 original
my moving = adaptive original
say moving.events[0].tones[1].hz
say moving.events[1].tones[2].hz
~~~

- `retune 53` は基準音を保ち、[読み取り時と同じ比の表](#12-平均律のミをどう移すか)を使って各音を 53 平均律の段に移す。分割数は 1～1200。たとえば `retune 31 original` も使える。
- `adaptive` は和音に合わせて周波数を決める。伸ばしている音がなければ、最低音を元の高さに保つ。最初のラはファの 5/4 倍、次のラはレの 3/2 倍になる。譜面上の半音番号 `step` は保ち、演奏に使う `hz` が変わる。

どちらにも元の **12 平均律の譜面**を渡す。変換の結果を次の変換に渡すと、段数と周波数から元の半音番号を復元できない場合がある。
譜面には調律方式の印がないため、12 平均律と矛盾する入力だけを検出できる。マス数、休符、タイ、打楽器の強弱はそのまま残る。

### 和音の途中で一音だけ伸ばす

複数の声部で 1 マスの長さをそろえ、`adaptive_all` に一緒に渡す。

~~~text
use std::mark::score::*

my a = read_score("9 - | - -")
my bass = read_score("5 - | 2 -")
my top = read_score("12 - | 5 -")
my voices = [a,bass,top]
my equal = voices.map: retune 53
my held = adaptive_all voices
say held[0].events[0].tones[0].hz
say held[1].events[1].tones[0].hz
~~~

3 マス目に入るレは、伸ばしたラに対して 2/3 倍の約 291.02 Hz になる。
ここでラの譜面を `"9 - | 9 -"` に変えると、レは元の約 293.66 Hz に戻り、ラがレに合わせて動く。
輪唱にも `adaptive_all: canon 3 2 theme` の形で使える。結果は元の声部順で、`\piano_roll(held)` と `\perform_all(held)` にそのまま渡せる。

適応調律では、新しい音が入るたびに、その時点で鳴り続ける音を固定する。同じ音名はオクターブが違っても同じ幅だけ動かす。
各音程の目標は狭い向きに 1～5 半音なら順に 16/15、9/8、6/5、5/4、4/3、6 半音なら 600 セント。
逆向きでは比を逆にする。たとえば 10 半音上は 2 半音下の 1 オクターブ上なので、目標は 16/9 になる。
すべての目標が同時に成り立たない場合は、音名の各組について、目標からのずれをセントで測った二乗の合計を最小にする。
音が重なり続けると、基準からのずれが次の和音に引き継がれる。全員が音を離すと、次の和音の最低音から決め直す。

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

一つの区間に書いたパートは同時に始まる。台詞、subtitle、hold などで指定した区間に余りがあれば、音符を繰り返さずに待つ。離鍵後の余韻は次の区間に残る。動画の末尾では音を短く減衰させる。

| 引数 | 既定値と指定方法 |
|---|---|
| sound | [16 音色の名前](#名前で選べる-16-音色)か自作した音色を指定する。drum には打楽器の名前を渡す。 |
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
