# Yumarkの動画

`yulang movie`は、[Yumarkの原稿](./documents.md)に書いた紙面と演出からMP4を作る。
0.2.0-previewでは映像の大きさは1,280×720ピクセル、毎秒30フレーム（30 fps）である。
次の例では、表題を1秒、3点を線で結ぶ様子を1秒映す。

[入門「月夜の湖を飛ぶ蛍」](./first-video.md)では、3秒のアニメーションを作る。
[「ベルの音に波紋を合わせる」](./first-sync.md)では、演奏の始まりと、個々の音が鳴る瞬間を使い分ける。

## 書き出しに必要なツールをそろえる

PDFを出力できるネイティブ版の[CLI](./cli.md)と書体を使う。
[リリース](https://github.com/momota1029/yulang/releases)の`yulang-with-fonts`を使う場合、展開した`bin`と`share`は同じディレクトリに置く。
書体を別に用意した場合は、そのディレクトリを`YUMARK_FONTS`に指定する。
原稿はプログラムとして実行されるため、信頼できるファイルを使う。

| 目的 | この例で追加するもの |
| --- | --- |
| `run`で紙面を確認する | なし |
| `movie --plan`で時刻表を作る | Python 3.10以上、NumPy、Popplerの`pdfinfo` |
| `movie`でMP4を作る | 上記に加え、Pillow、cairocffi、Cairo、Popplerの`pdftoppm`、libx264とAACが使えるFFmpeg |

次の`sh`の例は、作業ディレクトリにPythonの仮想環境を作り、動画用のパッケージを入れる。
Cairo、Poppler、FFmpegは別途用意する。
この例には台詞がないので、音声合成用のVOICEVOXは不要である。

```sh
python3 -m venv .venv
export YUMARK_MOVIE_PYTHON="$PWD/.venv/bin/python"
"$YUMARK_MOVIE_PYTHON" -m pip install 'numpy>=2,<3' 'pillow>=11,<14' 'cairocffi==1.7.1'
```

## `write_movie`で場面と長さを指定する

`write_movie`に毎分の拍数`bpm`と原稿を渡す。
`hosts=false`で話者の図形を消す。
次の原稿を`path.yu`に保存する。

```yulang-fragment
use std::mark::movie::*
use std::mark::drawing::*

my points = [pt(9000,20000), pt(31000,5000), pt(53000,20000)]
my board() = drawing 62000 34000:
    fill (ink 16 34 70): rect(pt(0,0),pt(62000,34000))
    for p in points:
        fill (ink 255 214 88): circle(p,900)

write_movie(bpm=120, hosts=false, manuscript::get())

...

\card[Three points][Follow the line]

\fade(1)

\hold(2)

\scene{
    \board()
}

\trace(ink=ink(95,242,212),width=4,beats=2,points)

\subtitle(2)[Up and down]
```

`...`の後では命令を空行で区切る。
`\card`は表題のページを作る。
`\scene`はブロックに書いた図や文章を1ページに組む。
`\hold(2)`は字幕なしで2拍、`\subtitle(2)[…]`は字幕付きで2拍の区間を作る。
次の場面まで同じ紙面を使える。
字幕は2行に収まる長さにする。

`\fade(1)`は白から1拍で紙面を映す。
`\trace`は`points`の各点を順番に結び、各辺に同じ時間を割り当てる。
どちらの演出も直後の区間だけに効く。
演出で原稿を終えると、表示する時間が決まらないためエラーになる。

## `drawing`と`trace`の位置を合わせる

動画の紙面は640×360ポイントで、1場面を1ページに収める。
`\scene`の先頭に`drawing 62000 34000`の図を置くと、図と`\trace`で同じ点を使える。
原点は紙面の左端から10ポイント、上端から8ポイントにある。
右と下が正の向きで、座標の100が1ポイントに当たる。

例では`board`が黄色い点を描き、`\trace`がその上に線を描く。
字幕や話者を表示する場合は下部77ポイントを空けておく。
[星を一筆で描く原稿](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/stars.yu)では、点の列を関数で計算している。

## `bpm`から時刻とフレーム番号を求める

テンポが一定なら、`bpm`は1から600までの整数で、1拍は`60 / bpm`秒に当たる。
120なら1拍は0.5秒、30 fpsでは15フレームになる。
先頭から0拍、2拍、4拍の位置を秒とフレーム番号に換算する。

```yulang
my beats = [0, 2, 4]
say: beats.map: \b -> b * 0.5
say: beats.map: \b -> b * 15
```

```text
[0.0, 1.0, 2.0]
[0, 30, 60]
```

フレーム番号は0から始まり、区間の終点を含まない。
表題は0～29、線を引く場面は30～59である。
2辺を1拍ずつで描くので、線の先端は1.5秒後のフレーム45で中央の点を通る。
1拍のフレーム数が整数にならない場合は、先頭からの通算拍数で境界を求め、最も近いフレームに丸める。

## `run`と`movie --plan`で紙面と時刻表を確認する

`path.yu`のあるディレクトリで実行する。
最初のコマンドは静止した紙面を`board.pdf`に、演出の指示を標準出力に書く。
次のコマンドはMP4の圧縮を省き、`path.movie/`に確認用のファイルを作る。

```sh
yulang run -o board.pdf path.yu
yulang movie path.yu --plan -o path.mp4
```

| ファイル | 確認する内容 |
| --- | --- |
| `storyboard.pdf` | 表題と点の2ページ。動く線は動画で重ねる。 |
| `timing.json` | `fps`は30、`frames`は60。`cues`の各区間に開始の`start`と終了の`end`が入る。 |
| `subtitles.srt` | 1秒から2秒までの字幕。 |
| `mix.wav` | 動画と同じ長さの音声。この例は無音。 |

## `yulang movie`でMP4を書き出す

`--plan`を外すと、同じ原稿から`path.mp4`と確認用のファイルを作る。

```sh
yulang movie path.yu -o path.mp4
```

`-o`を省くと原稿の隣に同じ名前で拡張子が`.mp4`のファイルができる。
再実行すると同名の出力を置き換える。
`--plan`だけなら既存のMP4はそのまま残る。

[音楽](./music.md)を付ける場合は、`--music`で手元のWAVファイルを指定できる。
モノラルかステレオの整数PCMを使う。
台詞や音声合成を加える手順は[動画の作例と音声の利用条件](https://github.com/momota1029/yulang/blob/main/examples/yumark_movie/README.md)にある。
