# 一つの原稿から発表スライドを作る

[main.yu](main.yu) は線分の中点から二次ベジエ曲線を作る二枚のスライド。
図は `drawing` に渡す Yulang の関数で描き、幅と位置は `place` で決める。
リポジトリのルートで次を実行する。PDF と PPTX には論文と同じ書体が必要になる。
`YUMARK_FONTS` を使う場合は Latin Modern Math、原ノ味明朝 Regular、原ノ味角ゴシック Medium のあるディレクトリを指定する。

```sh
cargo build --release -p yu-core --features syntax,pdf --bin yulang
target/release/yulang examples/yumark_slides/main.yu -o talk.pdf
target/release/yulang examples/yumark_slides/main.yu -o talk.pptx
target/release/yulang examples/yumark_slides/main.yu -o talk.tex
xelatex -no-shell-escape -halt-on-error talk.tex
xelatex -no-shell-escape -halt-on-error talk.tex
```

段落や図を順に見せる場合は[段階表示の作例](../yumark_steps/README.md)を参照。
最小の例は次のようになる。

```yu
use std::mark::format::*
use std::mark::slides::*

write_presentation manuscript::get()

...

\slide[二次曲線]{
\place(x=420, y=90, width=240, height=180){ここに注記を置く。}

始点と終点の間で $t$ を動かす。中点を使う場合は $t=1/2$ となる。
}
```

## 出力を選ぶ

| 書き手 | 出力 | `-o` を省いた場合 |
| --- | --- | --- |
| `write_presentation` | `output_path()` の末尾が `.pdf`、`.pptx`、`.tex` のどれかで選ぶ。その他は診断 | PDF |
| `write_slides` | PDF | 原稿の隣の `.pdf` |
| `write_pptx` | PowerPoint | 原稿の隣の `.pptx` |
| `write_beamer` | LaTeX の beamer | 原稿の隣の `.tex` |

固定の書き手では `-o` は保存先にだけ使う。プレビューはどの書き手でもスライドを表示する。
エディターの明示的な TeX 書き出しは beamer になる。

## 図の横と下に本文を流す

- 一枚は 720 × 405 pt。本文の余白は上下左右 32 pt。題と本文を合わせて一枚に収める。
- `place` の四つの数値は用紙の左上から測った整数 pt。右が x、下が y の正方向。
  図そのものの寸法には従来どおり `drawing` の単位を使う。矩形に入る大きさの図を用意する。
- 配置順にかかわらず、各行はその高さに重なった矩形を避ける。
  空きが複数あれば最も広い区間を使い、同じ幅なら左を使う。
  全幅が塞がると下へ送る。重ねて置くだけなら `wrap=false` を指定する。
- [見本](main.yu)の一枚目で `x=420` を `x=350` に変えると、図が左に動き、その横の行が短くなる。
  二枚目は `wrap=false` なので、図を動かしても本文の位置は変わらない。

## 出力先での編集と制限

PPTX では本文を行内の連続した書式ごとにテキストボックスにする。図のラベルも文字として編集できる。
図と数式はベクトル図形になる。数式エディター用の式、フォントの埋め込み、リンクは未対応。
置き換えられたフォントの字幅によって見た目が変わる。図を移動した後の本文の再配置は Yumark で行う。

TeX では各スライドが `frame`、図は TikZ、数式は LaTeX の式になる。和文は XeLaTeX、英文は pdfLaTeX が基本。
行分割は TeX が再計算し、別行数式やリストなどのブロックは開始位置の空き幅を使う。
出力した TeX の組版時に高さ超過の警告が出た場合は、本文や配置を調整する。
論文の前付、章節見出し、脚注、段組み、配置枠の入れ子はこの見本の対象外。
物理ページに依存する `defer` は TeX に変換できない。

## 紙面から位置を変える

対応する fuzukue で主原稿を開き、Yumark プレビューの一枚目の曲線をつかむ。
左へ 60 pt、下へ 20 pt 動かすと、図の左に入る文字数が減る。
放すと原稿の `x=420, y=90` が `x=360, y=110` になる。取り消しは一回で両方に効く。
二枚目では `wrap=false` により、本文の位置を保って図だけが動く。
一枚目を `x=400+20` に変えてから図をクリックすると、式を含む `\place` を開いて編集できる。

ネイティブの `yu_core::yumark::Session` と `yumark_canvas` の `place` がこの仮組版を担う。
`build` の `features` に `place` があれば、`area.panels` の添字を全ページ共通の
`panel` として使う。`source.command` は主原稿中の UTF-8 バイト範囲（終端を含まない）。
`source.x` と `source.y` が両方とも範囲のときだけ移動できる。
プリアンブルの引用、別名、子ファイルなど末尾文書の直接の呼び出しに対応しない場合や、同じ呼び出しを繰り返し描いた場合は `source` がない。

```json
{"op":"place","revision":1,"panel":0,"x":360,"y":110}
```

この要求は、その版の配置枠だけを移動し、本文と `defer` を組み直した一枚を返す。
確定済みの紙面、差分の基準、PDF・TeX の書き出しは変化しない。確定には、
同じ原稿の二つの座標を編集して新しい版を `build` する。寸法超過や古い版はエラーになる。
[検査](../../tools/census/yumark_place.py)は `YUMARK_FONTS` を設定して
`python3 -B tools/census/yumark_place.py target/release/examples/yumark_canvas` で実行できる。
