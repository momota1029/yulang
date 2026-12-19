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
