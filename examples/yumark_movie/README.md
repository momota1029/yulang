# 組版言語で、作曲。　PAPER BEAT

[![ペン先の帽子の書き手とヘッドホンのうさぎが、原稿から曲を作る仕組みを紹介する](previews/paperbeat.jpg)](previews/paperbeat.mp4?raw=true)

同じ数列が、画面では点の列になり、耳には旋律として届く。動画の 4 秒目から、音が鳴るたびに次の点へ移る黄色い丸を追ってみよう。原稿の冒頭で `motif` の数字を一つ変えると、点の高さと音の高さが一緒に変わる。

[曲だけを書く](score.md#曲だけを書く)ときは、ネイティブ版の Yulang があればよい。
`yulang wav examples/yumark_movie/audio.yu -o audio.wav` で[コード進行と自作の音色](audio.yu)を 8 秒の WAV にできる。

[演奏を組み立てて聴く](score.md#演奏を組み立てて聴く)では、[4 パートの曲](band.yu)を
`yulang play examples/yumark_movie/band.yu --watch` で繰り返し、保存しながら作曲する。

| 見る・聴く | 長さ | 原稿 |
|---|---:|---|
| [Yulang と Yumark の解説動画](previews/paperbeat.mp4?raw=true) | 44 秒 | [paperbeat.yu](paperbeat.yu) |
| [音のかがみ](previews/mirror.mp4?raw=true) | 13 秒 | [mirror.yu](mirror.yu) |
| [8音のからくり](previews/clockwork.mp4?raw=true) | 32 秒 | [clockwork.yu](clockwork.yu) |
| [3 声の輪唱](previews/canon.mp4?raw=true) | 6 秒 | [canon.yu](canon.yu) |
| [ピアノロールと音の時計](previews/score_view.mp4?raw=true) | 5 秒 | [score_view.yu](score_view.yu) |
| [3 音 × 5 打](previews/compose.mp4?raw=true) | 24 秒 | [compose.yu](compose.yu) |
| [倍音から作る音色](previews/timbre.mp4?raw=true) | 15 秒 | [timbre.yu](timbre.yu) |
| [8 拍で明るくなる和音](previews/morph.mp4?raw=true) | 8 秒 | [morph.yu](morph.yu) |
| [8 拍で左から右へ](previews/breeze.mp4?raw=true) | 約 9 秒 | [breeze.yu](breeze.yu) |
| [音に、名前を。](previews/labels.mp4?raw=true) | 約 9 秒 | [labels.yu](labels.yu) と [音に合わせる書き方](score.md#演奏に名前を付けて映像から呼ぶ) |
| [音の庭](previews/garden.mp4?raw=true) | 9.6 秒 | [garden.yu](garden.yu) と [演奏をエフェクトで書く](score.md#演奏をエフェクトで書く) |
| [鈴ひとつ、こだまと余韻](previews/rooms.mp4?raw=true) | 15 秒 | [rooms.yu](rooms.yu) と [こだまと余韻を重ねる](score.md#こだまと余韻を重ねる) |
| [同じ候補から、小さく進む旋律と大きく跳ぶ旋律を選ぶ](previews/improv.mp4?raw=true) | 14.4 秒 | [improv.yu](improv.yu) と [即興を自分の関数で採点する](score.md#即興を自分の関数で採点する) |
| [ふたりの即興](previews/dialogue.mp4?raw=true) | 19.2 秒 | [dialogue.yu](dialogue.yu) と [二人で交互に即興する](score.md#二人で交互に即興する) |
| [伴奏を替えて旋律を選び、調律を替えて聴く](previews/resonance.mp4?raw=true) | 16 秒 | [resonance.yu](resonance.yu) と [伴奏との響きでテイクを選ぶ](score.md#伴奏との響きでテイクを選ぶ) |
| [同じ旋律にコードを付ける](previews/answer.mp4?raw=true) | 16 秒 | [answer.yu](answer.yu) と [旋律に伴奏を付ける](score.md#旋律に伴奏を付ける) |
| [16 音色の試聴](previews/palette.mp3?raw=true) | 40 秒 | [palette.yu](palette.yu) |
| [関数で書くコード進行](previews/harmony.mp4?raw=true) | 16 秒 | [harmony.yu](harmony.yu) |
| [同じラを弾き直すか、伸ばすか](previews/retune.mp4?raw=true) | 16 秒 | [retune.yu](retune.yu) |
| [PAPER BEAT インスト版](previews/single.m4a?raw=true) | 34 秒 | [single.yu](single.yu) |
| [12 平均律と 53 平均律の聴き比べ](previews/third.mp4?raw=true) | 6 秒 | [third.yu](third.yu) |
| [透過 PNG で口と目を動かす](previews/portraits.mp4?raw=true) | 6 秒 | [portraits.yu](portraits.yu) と [立ち絵](poses/) |

解説と立ち絵の声は VOICEVOX:四国めたん、VOICEVOX:ずんだもん。二人の絵と曲はこの作例のために作った。試聴用に解説動画の映像を再圧縮し、インスト版は WAV から AAC に変換した。解説動画の試聴版では画面上のコードが旧表記の `play` で、現在の原稿は譜面の値を `perform` で演奏する。

## 譜面を描いて演奏する

[譜面の図と演奏の書き方](score.md)では、`piano_roll` と `clock` に単独の譜面や声部のリストを渡す。
`perform` と `perform_all` のあとに長さを指定しなければ、演奏が終わるまでが一区間になる。
[短い原稿](score_view.yu)で `canon 3 2 theme` の 2 を 1 にすると、音と図の両方で間隔が半分になる。

[同じラを弾き直すか、伸ばすか](score.md#同じラを弾き直すか伸ばすか)では、12 平均律の譜面を
`retune 53` で 53 平均律に移し、`adaptive` と `adaptive_all` で和音に合わせて調律する。

[3 音を 5 回弾くと、次の小節は何の音から始まるか](compose.md)では、`std::mark::compose` を使って
音列とリズムを別々に組み立てる。反復する位置を変えて聴き比べ、後半ではベース、キック、分散和音を重ねる。

[関数を並べてコード進行を作る](compose.md#関数を並べてコード進行を作る)では、
`[m7 2, dom7 7, maj7 0]` を C と F で弾き、最後の和音を自分で書いた関数に替える。

[音色を作って描く](score.md#音色を作って描く)では、倍音の強さから音色の値を作る。
同じ値を `timbre_view` に渡すと原波形と倍音の図になり、`perform` に渡すと演奏になる。

[音量・左右の位置・テンポを動かす](score.md#音量左右の位置テンポを動かす)では、和音を伸ばしたまま
左から右へ移動させる。合奏が 80 BPM から 140 BPM に加速すると、図の進行も速くなる。

## 短い会話を書く

[最小の会話](first.yu)は、2 枚の紙面を交互に読む 4 つの台詞からなる。[星を一筆で描く](stars.yu)では、整数の列から紙面の星と動画の軌跡を描く。26 秒付近の数え上げは、数字を一つ読むたびに線が次の頂点へ着くようにした。

~~~text
use std::mark::movie::*

write_movie(bpm=120, manuscript::get())

...

\card[原稿が、しゃべる？][Yumark で動画を作ろう]

\zunda[この原稿、しゃべるのだ？]

\metan[今あなたが読んだのが、その原稿よ。]
~~~

[音に合わせて文字と図を動かす](beats.md)には、2 秒の最小例と 16 秒の作例がある。音声合成は使わない。

[音のかがみ](mirror.yu)では、8 音の旋律を上下反転し、元の旋律と重ねて聴く。
[8音のからくり](clockwork.yu)では、同じ旋律を逆から弾き、音の長さを変え、最後に 3 声の輪唱を作る。
[輪唱だけの短い原稿](canon.yu)で `canon 3 2 theme` の 2 を 1 にすると、各声部が 1 拍ずつ遅れて入る。
[音符を並べ、絵を動かす](score.md)では、Yulang で譜面を作り、調律した音を図にも使う。曲だけの WAV 出力、話者の立ち絵の差し替えも扱う。

## 最初の書き出し

リポジトリのルートで実行する。原稿は通常の Yulang プログラムとして実行される。信頼できるファイルを使う。

~~~sh
cargo build --locked -p yu-core --features syntax,pdf --bin yulang
export YUMARK_FONTS="$HOME/.yulang/share/yulang/fonts"
target/debug/yulang -o board.pdf examples/yumark_movie/first.yu
~~~

書体は [PDF の出力に使うもの](../../README.ja.md#yumark-原稿を-pdf-に組む)を指定する。通常の実行では紙面を PDF に、編集指示を標準出力に書く。ここまでは Python も音声モデルも不要。

動画を作るには Python 3.10 以降、NumPy、Pillow、cairocffi、Cairo、Poppler の pdfinfo と pdftoppm、FFmpeg の libx264 と AAC を使う。Linux x86_64 で下の手順を使うと、専用の Python 環境と VOICEVOX の CPU 版、辞書、二人の声のモデルを用意できる。初回のみネットワークと venv、pip の --python オプション、curl、tar、sha256sum が必要になる。実行前に[音声の利用条件](#音声の利用条件)を確認する。

~~~sh
export YUMARK_MOVIE_HOME="$HOME/.local/share/yumark-movie"
bash tools/yumark_movie/setup-voicevox.sh "$YUMARK_MOVIE_HOME"
target/debug/yulang movie examples/yumark_movie/paperbeat.yu --score -o paperbeat.mp4
target/debug/yulang movie examples/yumark_movie/portraits.yu -o portraits.mp4
~~~

台詞のない作例には VOICEVOX が不要。上記の専用環境を使わない場合は、次のように動画用の Python だけを用意できる。Cairo、Poppler、FFmpeg と書体は別途用意する。

~~~sh
python3 -m venv "$HOME/.local/share/yumark-instrumental"
export YUMARK_MOVIE_PYTHON="$HOME/.local/share/yumark-instrumental/bin/python"
"$YUMARK_MOVIE_PYTHON" -m pip install 'numpy>=2,<3' 'pillow>=11,<14' 'cairocffi==1.7.1'
target/debug/yulang movie examples/yumark_movie/third.yu -o third.mp4
target/debug/yulang movie examples/yumark_movie/score_view.yu --score -o score_view.mp4
target/debug/yulang movie examples/yumark_movie/retune.yu --score -o retune.mp4
target/debug/yulang movie examples/yumark_movie/compose.yu --score -o compose.mp4
target/debug/yulang movie examples/yumark_movie/timbre.yu --score -o timbre.mp4
target/debug/yulang movie examples/yumark_movie/palette.yu --score -o palette.mp4
target/debug/yulang movie examples/yumark_movie/harmony.yu --score -o harmony.mp4
target/debug/yulang movie examples/yumark_movie/mirror.yu --score -o mirror.mp4
target/debug/yulang movie examples/yumark_movie/canon.yu --score -o canon.mp4
target/debug/yulang movie examples/yumark_movie/clockwork.yu --score -o clockwork.mp4
target/debug/yulang movie examples/yumark_movie/single.yu --plan --score -o single.mp4
~~~

最後のコマンドでは single.movie/score.wav ができる。音楽だけを試すときは --plan で映像の圧縮を省ける。Python は環境変数 YUMARK_MOVIE_PYTHON、上記の専用環境、python3 の順に選ぶ。専用環境の場所を指定した場合はそこにある .runtime/bin/python を使う。音声モデルのディレクトリは --voicevox でも指定できる。

## 台本の読み方

空行で命令を区切る。場面を指定し、必要な演出を書いてから、台詞や待ち時間を書く。次の場面を指定するまで同じ紙面を繰り返し使う。台詞を長くすると声が収まるまで一拍ずつ尺が延び、後続の映像、字幕、章の開始も一緒に動く。

| 原稿での指定 | 動作 |
|---|---|
| `\card[見出し][補足]` | 青い背景の紙面を作る。見出しは全角 14 字、補足は 27 字程度までが目安。 |
| `\scene{本文}` | 数式や作図を含む任意のブロックを 1 ページに組む。 |
| `\zunda[台詞]` と `\metan[台詞]` | ずんだもんと四国めたん。既定の話速は 108% と 106%。 |
| `\speak(beats=4,speed=110,read = "よん",zundamon)[4]` | 最短 4 拍で読みを指定する。話速は 50～200%。もう一方の話者は shikoku_metan。 |
| `\chant(zundamon,star_count)[0、3、6、1、4、7、2、5、0！]` | 文字列のリストを一拍一語で読む。無音の余白を詰めても一拍に収まらない語はエラーになる。 |
| `\clip(actor=shikoku_metan,"02.wav")[台詞]` | 手元の WAV を使う。actor は口の動きを割り当てる。省略時はどちらの口も動かない。 |
| `\hold(2)` と `\subtitle(2)[考え中]` | それぞれ字幕なし、字幕ありで 2 拍待つ。 |
| `\music(gain=40,delay=30,"score.wav")` | 最初の紙面より前に一度だけ置く。音量 40%、開始を 30 ミリ秒遅らせ、曲が短ければ繰り返す。 |
| `\sfx(at=1,gain=80,"tap.wav")` | 次の台詞の開始から 1 拍後に効果音を重ねる。 |
| `\chapter[一筆の条件]` | 次の区間の先頭から MP4 の章を始める。 |
| `\fade(1)` と `\wipe(1)` | 白からのフェードイン、左からのワイプインをそれぞれ 1 拍かけて行う。 |
| `\zoom(x=320,y=140,120)` | 紙面上の点を固定して 120% まで拡大する。単位はポイント。 |
| `\trace(ink=mint,width=3,beats=5,star 5 2 5)` | 5 拍で点のリストを順に結ぶ。各辺に等しい時間を割り当てる。拍数の省略時は区間の終わりまで使う。 |
| `\spot(at=2,vertex 6 1)` | 開始の 2 拍後から指定した点を強調する。 |

表の変数と関数は [stars.yu](stars.yu) に定義した。演出は直後の台詞、字幕、待ち時間、演奏などの一区間だけに適用する。at は区間の先頭を 0 とする整数の拍数。音量は 0～200%。WAV はモノラルかステレオの整数 PCM を使う。原稿中の相対パスは原稿の位置、コマンドラインの相対パスは実行した場所を基準にする。

紙面は 640 × 360 ポイントで、動画は 1280 × 720、毎秒 30 フレーム。作図を本文の先頭に置いた場合、trace と spot は幅 62000、高さ 34000 の作図と同じ座標を使う。紙面上の原点は左から 10、上から 8 ポイントで、座標の 100 が 1 ポイントに当たる。字幕と二人の図形が入る下部 77 ポイントは空けておく。字幕はテキスト 2 行まで。write_movie に hosts=false を渡すと丸と四角を消せる。字幕もない区間では紙面を下端まで使える。

## 音と映像を確かめる

~~~sh
target/debug/yulang movie examples/yumark_movie/stars.yu -o stars.mp4 --plan
target/debug/yulang movie examples/yumark_movie/single.yu --plan --score -o single.mp4
target/debug/yulang movie examples/yumark_movie/stars.yu -o stars.mp4 --music single.movie/score.wav --timings
~~~

--plan で紙面、時刻表、字幕と音だけを作れる。既存の MP4 はそのまま残る。--music で曲を指定すると原稿の音楽ファイルより優先する。原稿の BPM に合う手元の WAV も使える。--timings で処理ごとの秒数を表示する。

stars.mp4 を指定すると、stars.movie/ に storyboard.pdf、timing.json、subtitles.srt、mix.wav と cache/ ができる。再度書き出すと同名の出力を置き換える。cache/ の音声や映像には原稿の内容が含まれる。不要になったら削除できる。--cache で保存場所を変更できる。

## 音声の利用条件

- VOICEVOX:ずんだもん
- VOICEVOX:四国めたん

出力した動画を配布するときは、使用した音声のクレジットを動画内や説明欄など見える場所に残す。[VOICEVOX](https://voicevox.hiroshiba.jp/term/)、[音声モデルの案内](https://github.com/VOICEVOX/voicevox_vvm/blob/0.17.1/README.md)、[音源利用規約](https://www.zunko.jp/con_ongen_kiyaku.html)を参照。音声を他の人が再利用する場合は、各音声ライブラリの利用条件を次の利用者にも引き継ぐ。書き出し時に合成した声は MP4 のコメントと時刻表にも記録する。外部 WAV の権利と表示は個別に確認する。丸と四角はこの作例のために作った図形。
