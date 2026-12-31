# 一つの原稿から発表スライドを作る

[main.yu](main.yu) は線分の中点から二次ベジエ曲線を作る二枚のスライド。
図は `drawing` に渡す Yuami の関数で描き、幅と位置は `place` で決める。
リポジトリのルートで次を実行する。PDF と PPTX には論文と同じ書体が必要になる。
`YUMARK_FONTS` を使う場合は Latin Modern Math、原ノ味明朝 Regular、原ノ味角ゴシック Medium のあるディレクトリを指定する。

```sh
cargo build --release -p yu-core --features syntax,pdf --bin yuami
target/release/yuami examples/yumark_slides/main.yu -o talk.pdf
target/release/yuami examples/yumark_slides/main.yu -o talk.pptx
target/release/yuami examples/yumark_slides/main.yu -o talk.tex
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

## 画像と1ページのPDFを置く

原稿と同じフォルダに `図.png` を置く。次の行を `\slide[題]{…}` 内の独立した段落にする。

```yu
\place(x=420, y=90, width=240, height=180, wrap=false){\image("図.png")}
```

PNGのほかに、JPEGと1ページのPDFを使える。
たとえば `\image("図.pdf")` はPDF出力で元のページを図として埋め込む。
PPTX出力では、図の部分だけをPNGに変換する。

一つの枠には画像を一枚だけ入れる。縦横比を保って枠内の中央に収める。
`wrap=true` なら余白も含めた枠全体を本文が避ける。名前には英数字、和文などの文字、
空白、点、ハイフン、下線を使える。先頭の空白・点、パス、シンボリックリンクは使えない。

- `yuami` は PDF と PPTX に画像を埋め込む。ネイティブ出力では一枚 16 MiB、
  ビットマップは各辺8,192 px、16,777,216画素まで。PDFの図は各辺1～8,192 ptとする。
  画像の合計は64 MiB、67,108,864画素まで。同じ名前は一度だけ数える。
- beamer は `\includegraphics` で名前を参照する。別のフォルダへ書き出すときは、
  TeX を組むフォルダにも同名の画像を用意する。
- ネイティブのプレビューは `[-4, x, y, width, height, name]` を返す。
  クライアントが作業領域から画像を取得する。画像入り PDF はネイティブ CLI から出力する。
  Wasm のプレビューは画像の読み込みに未対応。

`build` の `slides` の各要素には、主原稿の標準の `\slide[題]{本文}` と照合できた場合に
`insertions` が入る。各段階に対し、次の `\pause()` または最後の `}` の直前を
その版の原稿の UTF-8 バイト位置で示す。挿入箇所が一意に定まらない場合はフィールドを省く。
原稿か表示中の段階が変わったら、古い位置を使わない。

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

## Beamer の原寸で組む

[beamer.yu](beamer.yu) は 160 × 90 mm の発表原稿。`std::mark::beamer::*` を開き、
`write_presentation manuscript::get()` のまま `-o` で PDF・PPTX・TeX を選ぶ。
位置は PDF ポイントで指定する。右端は約 453.54 pt、下端は約 255.12 pt。
手書きで小さな文字を使う例は `footnote_size` を参照。本文引数の型を
`_ -> [typography] rows` として、文字サイズを指定してから本文を組む。

```sh
cargo build --release -p yu-core --features syntax,pdf --bin yuami --example yumark_canvas
target/release/yuami examples/yumark_slides/beamer.yu -o talk.pptx
```

`std::mark::beamer::theme::*` の `beamer(theme = "Boadilla", …)` では、
第1階層の `\enumerate:` と `\itemize:` に丸いマーカーを使う。
数字は文字のまま残り、`colors = "seagull"` なら灰色の丸に黒字で入る。
`bullets = "dot"` は箇条書きだけを黒丸にする。`\item_label("(*)")` のような
個別のラベルには丸を描かず、番号も進めない。

### TeX の下書きを作る

原稿があるディレクトリで `YUMARK_FONTS` を設定し、次を実行する。
`YU` は Yuami リポジトリの絶対パスとする。

```sh
python3 "$YU/tools/yumark_beamer.py" talk.tex review.yu \
  --canvas "$YU/target/release/examples/yumark_canvas"
"$YU/target/release/yuami" check-map talk.tex review.yu
```

`review.yu` と `review.yu.map.json` を新規作成する。既存のファイルは置き換えない。
`--tex-document` が作った下書きをプレビューで実測し、収まらないときに分割するのは
このツールの処理。元の `frame` と続きは同じ対応表の項目に入り、`review` に
`frame split (height)` が付く。式が幅を超えた場合は原文に戻し、`math.formulas`
の `reason` に理由を残す。原稿と対応表には未公開の情報が含まれることがある。

- 16:9 の 10・11 pt 級、標準と Boadilla の余白、直接書いた `\setbeamersize` の
  左右余白、`\small`・`\scriptsize` などの文字サイズを扱う。本文のない前文を別の
  ファイルから読む処理はない。断片には既定値を使う。標準以外の版面には
  `write_configured 本文サイズ 左余白 右余白 下余白 manuscript::get()` を出力する。
- 幅が `\textwidth` の定数倍で本文全体が段組みのときは `\place` へ移す。
  前後に本文がある段組みは読み順に並べる。複雑なテーマ、任意のマクロ、
  オーバーレイ、TikZ の再現は手作業が要る。変換後の配置枠が収まらないときや
  分割位置が決まらないときは書き出し前に止まる。
- `--tex-document` は TeX を実行しない。組版できた下書きも数式・図・引用と
  文字の大小を原本と照合する。校合の確認済み状態は引き継がない。
