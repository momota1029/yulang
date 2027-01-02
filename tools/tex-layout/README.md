# TeX から移した Yumark の組版

Yulang のルートで次を実行する。ネイティブの組版には Latin Modern Math と原ノ味フォントを使う。書体の場所は `YUMARK_FONTS` で指定できる。指定を省くとインストール先と TeX Live から探す。

```sh
cargo build --locked -p yu-core --features syntax,pdf --bin yulang --example yumark_canvas
export PATH="$PWD/target/debug:$PWD/target/debug/examples:$PATH"
python3 -B tools/check-yumark-math-draft.py
```

最後のコマンドは TeX から変換した原稿と、別に書いた Yumark 原稿を一時ディレクトリで組版し、結果を比較する。PDF が異なる場合は Poppler の `pdftoppm` で比較する。

## 原本と複数の PDF の文字位置を比べる

Python に PyMuPDF を入れ、原本の後に比較する PDF を並べる。検査時に組版や補正は行わない。

```sh
python3 -B tools/tex-layout/compare_positions.py original.pdf direct.pdf roundtrip.pdf --out results
python3 -B tools/tex-layout/test_compare_positions.py
```

引数の順に `output1`、`output2` として集計する。`summary.csv` は文書単位、
`per-page.csv` は原本のページ単位の件数で、本文やパスを含まない。
PDF の文字を抽出順に NFKC 正規化し、英数字や漢字など `isalnum` を満たす文字をつなぐ。
すべての PDF で一度だけ現れる連続 13 文字の中央を照合点とする。
比較先を増やすと照合点が減ることがあるため、修正前後は同じコマンドに渡す。
`common` が小さい場合は `reference_unique` と `output_unique` も確かめる。
脱落した文章、図や文字の輪郭はこの方法だけでは検出できない。

同じページで横位置・ベースラインの差が各 1 bp 以内、文字サイズの差が 0.1 bp 以内なら
`match` と数える。それ以外はページの違い `page`、行の分割・結合の候補 `reflow`、
文字サイズ `size`、縦位置 `vertical` の順に振り分ける。残る横ずれは
行全体の移動 `horizontal`、行内で変わるずれ `spacing`、点が少ない行 `isolated` に分ける。
これらは位置から見た分類で、一つの段落の改行が後続の多数の `vertical` を引き起こすこともある。

## PDF 全体の濃度と罫線を比べる

PyMuPDF と NumPy を使う。原本と比較先を同じ解像度で描画するため、文字位置の照合から
外れる図、記号、繰り返しの多い数式も比較できる。結果には本文やファイルパスを含めない。

```sh
python3 -B tools/tex-layout/compare_ink.py original.pdf before.pdf after.pdf --out results --dpi 144
python3 -B tools/tex-layout/test_compare_ink.py
```

各ページの左上を原点とし、位置合わせや用紙に合わせた拡大縮小は行わない。注釈を除いて白地に
グレースケールで描画する。比較先は引数順に `output1`、`output2` とする。標準出力は集計の JSON で、
`--out` を指定すると次の CSV も保存する。

| ファイル | 読み方 |
| --- | --- |
| `ink-summary.csv` | 文書ごとの集計。`identical_pages` は画像の縦横の画素数と全画素の値が一致したページ数。`size_changes` は PDF の用紙寸法が異なるページ数。画素未満の寸法差で両方に数えることがある。 |
| `ink-pages.csv` | 同じページ番号の用紙寸法と各指標。ページ数の差は末尾の `missing_pages`、`extra_pages` で示す。はみ出した領域や存在しないページとの比較では不足側を白とする。途中の挿入によるページ番号のずれはそのまま残る。 |
| `ink-bands.csv` | ページ上端から約 24 bp ごとの帯を取り、差がある帯をページ内の差の大きい順に並べる。`rank=1` の `y0_bp` から `y1_bp` を最初に確認する。 |
| `ink-rules.csv` | 同一ページの罫線の対応。`vertical` は縦線が 1、横線が 0。各線の中心座標、長さ、太さと、比較先から原本を引いた差を bp で示す。欠落・追加は該当しない側の ID と寸法が空欄になる。 |

濃度は白を 0、黒を 1 として足す。`absolute_diff` は各画素の濃度差の絶対値の総和で、
濃くなった分 `darker` と薄くなった分 `lighter` の和に等しい。位置が変わると両方に差が出る。
`diff_ratio` は `absolute_diff / reference_ink` で、1 を超えることもある。原本の濃度が
0 の場合は空欄とする。結果は解像度や描画環境で変わるため、修正前後を同じ条件で比べる。

描画パス数 `reference_drawings`、`output_drawings` と罫線数は別に記録する。水平・垂直な線分と
矩形の枠を抽出し、短辺が 2 bp 以下、長辺が短辺の 3 倍以上の塗り矩形は 1 本の線に換算する。
曲線や画像内の罫線は線分の照合対象外となる。向きが同じで、両端の各座標の差が 3 bp 以内の
線を候補とし、近いものから一対一の対応を探す。`matched_rules` は対応した本数であり、
位置や長さ、太さの完全一致を意味しない。最大の絶対差は中心座標の各軸 `max_position_bp`、
長さ `max_length_bp`、太さ `max_width_bp` で確認する。対応しない線は `missing_rules`、
`extra_rules` に数える。線の色や破線の違いは画素ごとの濃度差に反映される。

## 同じ原稿から PDF と LaTeX を書き出す

`syntax,pdf` を有効にした CLI で、記事の書き出し先を `.tex` にすると、エディターと同じ
LaTeX 出力を利用できる。文書の冒頭で `amsart` や `article` を呼んでいる原稿をそのまま使う。
取り込み元の TeX は別に保管し、出力には別名を指定する。

```sh
yuami paper.yu -o paper.pdf
yuami paper.yu -o for-coauthors.tex
```

TeX 出力には PDF 用のフォントを必要としない。元のプログラムに出力処理がなければファイルは作られない。
LaTeX に対応していない描画処理だけを呼び出した場合はエラーになる。

upLaTeX の `jsarticle` を 11 pt などの倍率付きで組み、用紙寸法を DVI ドライバーに
任せていた場合は `jsarticle(size=11, papersize=false, manuscript::get())` と書く。
再出力時にクラスの `papersize` と hyperref の `setpagesize=false` を追加しない。
ドライバーの既定用紙が異なる環境では出力寸法を確認する。省略時はクラスによる寸法指定を維持する。
このオプションは直接 PDF の用紙寸法には影響しない。

## 文書ごとに行分割と改ページを選ぶ

`amsart` は初期値が `layout="tex"`、通常の `article` と `write_japanese` は `layout="yumark"`。
いずれも `layout` を変えずに `line_breaks` と `page_breaks` と `display_breaks` を個別に指定できる。
各項目の既定値 `"auto"` は文書の `layout` に従う。個別指定の値は `"tex"` と `"yumark"`。
次の例では AMS の書式を使い、英文の行分割を TeX 式、改ページを Yumark 式にする。

```text
use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*

amsart(size=11, page_breaks="yumark", emergency_stretch=1.5, manuscript::get())
...

\title: Notes on intervals
\author: A. Writer

# Introduction

The first observation applies to every bounded interval.
```

和文を含む AMS 原稿では `amsart(japanese="platex", manuscript::get())` または
`japanese="uplatex"` で和文のフォントメトリックを選ぶ。既定値は `"auto"`。
`check-yumark-jsarticle.py` はこの2種類を元の TeX と比べ、書き戻した TeX も
同じエンジンと dvipdfmx で組む。句読点、拗促音、欧文・数式との境界の座標を調べる。

通常の文書で改ページだけを変える場合は `std::mark::article::*` を読み込み、
`article(page_breaks="tex", manuscript::get())` と書く。
文書クラス、用紙、書体、数式番号、定理や証明の構造はそのまま残る。

* TeX 式の英文組みでは、両端揃えの段落で語間の伸縮と連続する行の詰まり具合を評価する。
  改ページは現在のページで高さ、伸縮する空き、見出し等のペナルティから候補を選ぶ。
  内蔵の組版処理だけで動き、TeX のインストールや参照 PDF は不要。
* Yumark 式では、通常の行分割と文書全体の空きを評価する改ページを使う。
  TeX 式の探索で制約を満たせない場合にも通常の探索を試す。
  段組み・jsclasses・スライドにはそれぞれ専用の処理がある。
* どちらも標準では、英単語の自動分綴や複合語のハイフン直後でページを分けない。
  `hyphen_pages=true` で許可できる。明示した改ページは維持する。
* `use std::mark::print::*` を読み込み、本文の段落の間に `\enlarge_page(lines=2)` と書くと、
  そのページだけ2行多く入る。`\enlarge_page(points=-3)` は3 TeX ポイント分短くする。
  1段組で使え、次のページで元の高さに戻る。`compact=true` は `\enlargethispage*` に対応する。

### 長い別行数式と英語の分綴辞書

```yu
amsart(layout="yumark", page_breaks="tex", display_breaks="tex",
       hyphen_patterns="ams", manuscript::get())
```

本文は Yumark 式で折り返し、改ページと長い別行数式には TeX 式を使う。
分綴辞書だけは AMS の例外を含むものを指定した。どの指定も文書全体に効く。

* `display_breaks="tex"` は、単独の別行数式が幅を超えるとき、二項演算子の
  前後を詰め、必要なら右余白を使って一行に保つ。両面とも用紙の端から
  1 em 以上を残せないときには折り返す。段組みや表の中で隣の列の幅は使わない。
  単段の jsclasses でリストの項目に続く別行数式は、項目の字下げを保ち、
  右余白だけを使う。枠内の式には適用しない。
  通常の括弧に囲まれた式では、添字が複数の文字や記号からなる場合も
  本体の二項演算子の前後を詰められる。添字の中の演算子の空きは変えない。
  AMS の式番号は必要に応じて式の上または下に移る。
* `display_breaks="yumark"` は本文幅で折り返す。どちらの設定でも著者が
  明示した行分けは維持する。折り返しには、式中に演算子などの候補が必要になる。
  二項演算子の前後を詰められる文書では、折り返した各行でもその空きを使い、
  行数が同じなら詰める量の少ない分け方を選ぶ。関係記号の空きや式番号の
  ための幅は使わず、行頭の二項演算子とその直後の項は一緒に置く。
* `hyphen_patterns="auto"` は本文の行分割と文書クラスに合わせる。
  `"yumark"`、`"tex"`、`"ams"` を選ぶと、[各辞書の規則](../../examples/yumark_english/README.md)
  を英文の分綴に使う。段落の `language` に書いた辞書と単語の例外はそちらが優先される。

js 系でもこの2項目を指定できる。自動のときは各和文クラスの設定を使う。
別行数式と辞書の選択はネイティブ組版用で、LaTeX に書き出すときには
強制改行や自動分綴の印を原稿に加えない。

### 語の途中で改ページする強さ

`amsart`、`article`、`jsarticle`、`ltjsarticle` などで共通に指定できる。
たとえば `jsarticle(broken_penalty=250, manuscript::get())` は
単語の途中をやや避け、LaTeX には `\brokenpenalty=250` と書き出す。
指定範囲は −9999〜10000。標準の 10000 は禁止、0 は追加の負担なし、
負の数はその位置を優先する。数値を指定したときは `hyphen_pages` より優先する。

TeX 式の本文では、その位置にかかる他のペナルティと合算する。
Yumark 式の一段組は最小ページ数を維持し、100 を一行分の余白の二乗に換算して
候補を比べる。段組みでは 10000 の禁止を適用する。
空白や手動改行の直前のハイフンには適用しない。空白なしで語をつなぐダッシュは
TeX 式の行分割に限って同じ扱いになる。

### 段落の先頭・末尾を守る

段落のどこでページを分けるかは、行の分割方法と独立に設定できる。
文書クラスの初期値を使い、変えたい項目だけを書く。

| 位置 | Yumark | LaTeX | `amsart` | `jsarticle`・`ltjsarticle` など | `article` |
| --- | --- | --- | ---: | ---: | ---: |
| 1行目の後 | `club_penalty` | `\clubpenalty` | 10000 | 150 | 10000 |
| 最終行の前 | `widow_penalty` | `\widowpenalty` | 10000 | 150 | 10000 |
| 別行立て数式の直前にある本文最終行の前 | `display_widow_penalty` | `\displaywidowpenalty` | 50 | 50 | 10000 |

たとえば次の AMS 論文では、英文の行分割は TeX 式、改ページは Yumark 式、
段落末尾の1行だけを次のページに送る負担は 150 にする。

```text
amsart(page_breaks="yumark", widow_penalty=150, manuscript::get())
```

各値は −9999〜10000。直後に別行立て数式がある本文の末尾には `widow_penalty` の代わりに
`display_widow_penalty` を使う。2行の段落では先頭と末尾の指定を足し、
語を分割するときは `broken_penalty` も加える。個別の指定または合計が 10000
以上ならそこでの改ページは禁止される。明示した改ページや一緒に置く指定は優先する。
LaTeX への書き出しでは、出力先のクラスの初期値と異なる指定をプリアンブルに置く。

| 設定 | `amsart` | `article` |
| --- | --- | --- |
| `leading` | 行送りを TeX pt で指定。標準は本文サイズ + 2、上限は 96 | 行送りを PDF ポイントで指定。標準は 17 |
| `indent` | 段落の字下げを TeX pt の整数で指定。標準は 12、範囲は 0〜120 | 字下げを PDF ポイントで指定。標準は 10 |
| `ragged_bottom` | `true` でページ下端に余りを残す。標準は `false` | 固定グリッド |
| `emergency_stretch` | TeX 式の最終調整で行に追加できる伸び。em 単位、標準は 0 | 専用の指定なし |

`amsart(leading=15, indent=0, ragged_bottom=true, manuscript::get())` のように、
変更した項目だけを指定できる。1 TeX pt は 1/72.27 インチ、1 PDF ポイント（bp）は 1/72 インチ。

### 段落の改行を選ぶ

文書設定には変更した値だけを書く。たとえば、英単語の自動分綴を止め、
もともと書かれたハイフンでの改行を許す場合は次のように書く。

```text
amsart(hyphen_penalty=10000, emergency_stretch=2, manuscript::get())
```

TeX 式で両端をそろえるときは、まず自動分綴なしで段落全体を試す。
収まらないときは辞書による分綴を加え、必要に応じて `emergency_stretch` を使う。
最初の試行を省くには `pretolerance=-1`、分綴を使う前に広い語間を許すには
`pretolerance=5000` と指定する。和文では禁則に従って候補を絞る。

AMS 論文で一部の段落だけ伸びの量を変えるときは、対象を字下げして囲む。
値の単位は em で、0 を指定するとその範囲では追加の伸びを使わない。

```text
\emergency_stretch(1.5):
    The two groups have orders given in the table above by just the integers 1234567890 and 314159.

The document setting applies here.
```

入れ子では内側の値が優先され、字下げを戻すと外側の値に戻る。
LaTeX への書き出しでは最後の段落を `\par` で終えてから設定の範囲を閉じる。

TeX 式の英文では [Plain TeX のパターン表](../../crates/yu-core/src/typeset/pdf/words/hyphen.tex)
を組み込んで参照する。原本のコメントと例外一覧を含めた無変更のファイルで、
組版時に TeX を起動する必要はない。AMS 論文では `amsart` 固有の英単語を優先する。
同じ単語を pdfLaTeX の `article` と `amsart` で調べた結果のうち、分綴位置が
変わるものだけを [一覧](../../crates/yu-core/src/typeset/pdf/words/amsart.txt) に収めた。
照合に使ったクラスは American Mathematical Society の `amsart` v2.20.6。
`python3 tools/tex-layout/ams_hyphens.py` で手元の TeX Live と再照合できる。
個々の段落では [英語の分綴規則と例外](../../examples/yumark_english/README.md) を指定できる。

AMS の TeX 式の行分けでは、辞書の分綴位置が `ff`、`fi`、`fl`、`ffi`、`ffl` の
合字の中にあっても候補にできる。たとえば `difficult` は行末で `dif-` と
`ficult` に分かれ、次の行頭の `fi` は合字になる。語が収まる行では元の合字を保つ。
分綴した語に付けたリンクは両方の行で使える。原稿にはハイフンを書き足さない。

空白なしでつないだ `North--South` と `North---South` は、TeX 式では
ダッシュの後ろだけに改行候補を置く。行末にはダッシュだけを印字し、追加の
ハイフンは出さない。この候補にも `explicit_hyphen_penalty` を使い、
そこで改行した行の直後には `broken_penalty` を適用する。

| Yumark | TeX | 初期値 | 範囲 | 役割 |
| --- | --- | ---: | ---: | --- |
| `pretolerance` | `\pretolerance` | 100 | -1〜10000 | 分綴なしの許容値。−1 で最初の試行を省略 |
| `tolerance` | `\tolerance` | 200 | 0〜10000 | 分綴を含む試行での許容値 |
| `line_penalty` | `\linepenalty` | 10 | -9999〜10000 | 各行で一定の加点 |
| `hyphen_penalty` | `\hyphenpenalty` | 50 | -9999〜10000 | 辞書による自動分綴 |
| `explicit_hyphen_penalty` | `\exhyphenpenalty` | 50 | -9999〜10000 | 複合語に書かれたハイフン直後の改行 |
| `relation_penalty` | `\relpenalty` | 500 | -9999〜10000 | 文中数式の関係記号の直後 |
| `binary_penalty` | `\binoppenalty` | 700 | -9999〜10000 | 文中数式の二項演算子の直後 |
| `adjacent_demerits` | `\adjdemerits` | 10000 | -100000000〜100000000 | 隣り合う行の詰まり具合の大きな差 |
| `double_hyphen_demerits` | `\doublehyphendemerits` | 10000 | -100000000〜100000000 | 連続する分綴 |
| `final_hyphen_demerits` | `\finalhyphendemerits` | 5000 | -100000000〜100000000 | 段落の最終行にまたがる分綴 |

各行では、語間の過不足を表す badness と `line_penalty` の和を二乗する。
改行位置のペナルティは正ならその二乗を足し、負なら二乗を引く。10000 でその位置を禁止する。
連続する行の評価に使う末尾3項目は、値をそのまま加える。
Yumark 式の欧文にも、自動分綴と明示したハイフンでの改行を禁止する指定が効く。
単語の途中でページだけを分けたくないときは、`broken_penalty` を使う。

`amsart`、`article`、和文のクラス関数と `breaking` は同じ引数名を使う。
LaTeX には上の初期値と異なる代入だけが出力される。

### Yumark 式で行数と分綴の優先度を決める

`amsart`、`article(english=true, ...)`、`breaking` には
`balance=line_balance(...)` を渡せる。次の例は行分けだけに Yumark 式を使う。
ページは AMS のままで、分綴の直後には改ページしない。

```yu
amsart(line_breaks="yumark",
       balance=line_balance(hyphen=4000, consecutive=15000),
       manuscript::get())
```

| 引数 | 初期値 | どのときに足すか |
| --- | ---: | --- |
| `line` | 100 | 行を一つ作るたび。大きいほど行数の少ない案を優先 |
| `hyphen` | 100 | 単語を分けて行末にハイフンを補ったとき |
| `consecutive` | 650 | 直前の行も単語を分けたとき。この行には `hyphen` の代わりに加算 |

いずれも 0〜100000000 の整数。行の詰まり具合に応じたコストと合計して、段落全体で比べる。
0 も指定できる。必ず自動分綴を止めたい場合は共通の `hyphen_penalty=10000` を使う。
TeX 式の行分けを選ぶと `balance` は休止し、元の方式に戻せば同じ設定が効く。
この値は LaTeX に書き出さない。和文クラスの行分けには和文の禁則と文字間隔を使う。

### 連続する分綴に上限を設ける

`amsart(hyphen_limit=2, manuscript::get())` は、英文の本文で分綴が3行続くのを防ぐ。
自動で補うハイフンと複合語の途中のハイフンを数える。ダッシュや明示的な改行は含まない。
`article(english=true, ...)` や `breaking` でも指定でき、TeX 式と Yumark 式の両方に効く。
`jsarticle(hyphen_limit=0, manuscript::get())` なら和文中の英単語を分けずに組む。
和文の句読点の禁則や段落の送りにはクラスの指定を使う。

上限には 0〜10000 の整数を使い、0 ならどちらの分割も避ける。省略または −1 なら自動。
分綴直後の改ページが禁止されていると、連続して分けた n 語が n+1 行を同じ紙面に拘束する。
そこでページに入る本文行数からも上限を計算し、指定があるときは小さい方を使う。
改ページを許す場合は指定した上限だけが残る。
`hyphen_limit` は LaTeX に書き出さない。幅の狭い段では長い語がはみ出すことがある。

### 表示式に続く空白を指定する

本文の行頭に単語間の空白を一つ残すには `\space;Next` と書く。
空白の幅はその位置の書体に従う。直接 PDF ではここで改行しない。
LaTeX には `{\space}Next` と出力する。先頭の波括弧で、別行数式の直後にも空白が残る。
数式の `$ x space y $` には従来の数式用の空白が入る。

### 指定した行で改行して行間を加減する

同じ段落の途中で行を変えるには `\newline()` を使う。次の行との間隔も変える場合は
`\linebreak(2.0)` で 2 pt 広げ、`\linebreak(-1.0)` で 1 pt 詰める。
`unit` に `pt`（既定）、`bp`、`mm`、`cm`、`in`、`em`、`ex` を指定できる。
欧文の `ex` は Computer Modern Roman の x の高さから換算する。
PDF では文字や数式の衝突を避けるため、行間を詰められる量に限りがある。

```yu
\thanks:
    North hall\newline()Old contact\linebreak(unit="ex", 0.4)South hall.
```

この例は1件の謝辞として扱う。LaTeX には `\thanks{...}` の中で
`\newline` と `\\[0.4ex]` を出力する。本文や謝辞の `textcolor` も保持する。

標準の `article` や `jsarticle` の著者に付ける脚注では、
`\author: Alice\thanks[Institute\newline()Contact]` のように書く。
著者名には同じ脚注記号が付き、所属と連絡先はそれぞれ別の行に置かれる。
再出力時も著者の `\thanks{...}` 内で改行する。

### 行を収めきれないとき

TeX 式では、最後の試行でも次の改行候補が一つも残らないときに、単語が右端を越える場合がある。
この最後の判断を `overfull` で選べる。Yumark の組版用なので LaTeX には書き出さない。

| 設定 | TeX 式の段落での動作 |
| --- | --- |
| `"auto"` | 既定値。欧文は TeX と同様に最後の候補を残し、和文では原則として全角の半分まで許す |
| `"tex"` | 通常の和文・欧文段落で、これ以上候補が残らない場合に限り、幅を超えた行を選ぶ |
| `"reflow"` | 幅を超える候補を使わず、語間の許容値を緩めて段落を組み直す |

和文の `"auto"` では、単段の本文や定理・証明の行末が行内数式で、
ほかに改行候補が残らないとき、表裏とも用紙の端に 1 em を残せる範囲で
式をその行に置く。表や枠、段組みの中、式の途中の改行には適用しない。
本文に直接書いた数字には、従来の許容幅を使う。

幅より長い分割不能な単語やオブジェクトがあるときは、分割位置や版面も調整する。
自動分綴を許せるなら、`hyphen_penalty` を 10000 未満に下げる方法もある。

### 長い式の上の帽子とチルダを選ぶ

Computer Modern の数式では、`widehat(A(n))` と `widetilde(M(n))` は既定で
AMS の規則に従う。添字の中でも、本文の数式サイズで測った幅が 2 em を超えると
AMS の字形を使う。実際に置く記号の大きさは添字のサイズに合わせる。

元の TeX が `amsmath` だけを読み込む場合など、LaTeX 標準の字形を保つには
`article(amsfonts=false, manuscript::get())` と書く。`amsart`、`jsarticle`、
`jsbook`、`jsreport` でも同じ指定を使える。数式の書き方は共通で、
この設定が切り替えるのは `widehat` と `widetilde` の二つだけである。
TeX に戻すときは使用した記号だけ標準の定義に戻し、他の AMS 記号を保つ。

### 欧文の行端と字幅を調整する

`amsart(lmodern=true, manuscript::get())` は本文の欧文に Latin Modern の
字幅、文字の組み合わせごとの詰め、語間の値を使う。数式でも数字や太字の寸法を
切り替え、和・積分・大きな括弧・分数の横線などには `omxlmex.fd` の指定に従って
10pt 固定の拡張フォントの寸法を使う。添字の大きさと数式軸は本文サイズに従う。
設定を省略すると Computer Modern の寸法を使い、拡張フォントも数式のサイズに合わせる。
pdfLaTeX に戻すときは、明示した Latin Modern に T1 を使う。
Computer Modern の本文は、1か所に Café や Noël があっても OT1 のまま組む。
`ą` や `þ`、引用符 `« »`、引用内の等幅の下線などは、その文字にだけ T1 を使う。
表題や柱の短縮表題に非 ASCII 文字があれば、`textcase` で大文字化する。
XeLaTeX では fontspec の文字コードを使う。
字形は内蔵の OpenType フォントを使うため、同じ寸法でも線の形が異なる場合がある。
この選択は次の行端・字幅の調整と独立している。両方の書体の寸法表を生成するには
TeX のフォントを用意して `python3 -B tools/tex-layout/metrics.py` を実行する。

和文の `jsarticle` では、本文中の数式と別行の数式で配列の行送りを切り替える。
標準の本文サイズで `array` と `matrix` は文中 16pt、別行 12pt になる。
同じ `align` 内では行間に固定の `jot` を使い、前後の空きはページの高さに合わせて伸縮する。

`amsart(microtype=true, manuscript::get())` で、句読点などを行端から少し出す処理と
欧文の字幅の微調整を有効にする。どちらも既定はオフ。TeX 式の行分割では
各行の候補を比べる段階からこの余裕を考慮し、決まった行の字幅を千分の一刻みで
最大 ±2% 調整する。文中数式でも、本文と同じ基準線に並ぶ OT1 の数字、丸括弧、
演算子などに適用する。例えば $f(123)+x=0$ では数字と括弧、加号、等号が対象になる。
$2^n$ や $\Gamma_i$ では、数字や立体のギリシャ文字の幅に合わせて添字の
開始位置を左右に移す。上下に添字があれば両方を同じ距離だけ移す。
イタリック体の変数、添字、分数、リンクを含む箱、別行数式、等幅のコードは幅を保つ。
`op("dist")` や `bmod` の文字、`\paren_ref` の式番号も幅を保つ。
行末では、式番号の閉じ括弧もはみ出しの対象になる。
数式の内部に改行候補を追加する処理は行わない。

| 有効にする処理 | 設定 | 再出力する LaTeX |
| --- | --- | --- |
| 両方 | `microtype=true` | `\usepackage{microtype}` |
| 行端のみ | `protrusion=true` | `\usepackage[expansion=false]{microtype}` |
| 字幅のみ | `expansion=true` | `\usepackage[protrusion=false]{microtype}` |

各機能を個別に指定したときはその値が優先される。例えば
`microtype=true, expansion=false` は行端だけを調整する。
`line_breaks="yumark"` を選ぶと、ネイティブ出力には Yumark の行分割を使う。
TeX への書き出しでは組版の設定を維持する。
任意のフォント用に書かれた設定ファイルや文中での局所的な切り替えには対応しない。

行端の表を再生成するには、pdfLaTeX、Latin Modern と microtype がある環境で
`python3 -B tools/tex-layout/protrusion.py` を実行する。固定した測定用の原稿を使う。
通常の組版には TeX を必要としない。
LaTeX 出力では `\linespread`、`\parindent`、`\brokenpenalty`、`\raggedbottom`、
`\emergencystretch` などで表現する。行とページの探索方法は Yumark 側の設定で、
書き出したファイルでは TeX エンジンが改行と改ページを決める。

## 和文の版面と欧文の書体を別々に指定する

`write_japanese` は A4 横書き一段組を使う。`em` は全角1字の幅、`leading` は行送りで、
単位はどちらも bp。`chars` と `indent` は全角の字数、`lines` は基準行数。
次の例では版面が 385 × 638 bp、字下げが 22 bp になる。

```text
use std::mark::format::*
use std::mark::article::*
use std::mark::jlreq::*

write_japanese(
    running="日英の組版",
    em=11, chars=35, lines=34, leading=19, indent=2,
    lmodern=true, english=true, line_breaks="tex",
    manuscript::get()
)
...

\title: 日英の組版

# はじめに
ここから書き始める。

An increasing sequence of functions converges under these hypotheses.
```

`lmodern` は欧文の書体、`english` は英語の辞書を使う分綴の有無を決める。
省略時はいずれも `false`。この例では和文の書体と見出しはそのままに、
欧文を Latin Modern で組み、改行判定に TeX 式、改ページに Yumark 式を使う。
再出力する LaTeX は XeLaTeX 用の `article` で、版面と段落設定を引き継ぐ。
手元だけの書体や分綴の切り替えで、共著者用の LaTeX は変わらない。

## 和文中の英単語を分ける

`jsarticle` と `ltjsarticle` の `emergency_stretch` は英単語を含む和文の最終的な
行分割にも使う。単位は本文の em。省略時はクラスの標準値を使い、`0` では追加の
伸びを使わない。調整は折り返しの選択に使い、紙面の語間は実際の空白で配分する。
分綴のハイフンは該当行だけに描き、ソース位置やコピー時の綴りに含めない。

`jsarticle`、`jsbook`、`jsreport` の既定値は、upLaTeX が本文書体を選ぶ前に
測った全角 3 字分（拡大前で約 28.87 TeX pt）になる。`nomag` の場合もこの値を使う。
`emergency_stretch` を明示すると、指定した本文の em が優先される。

定理の先頭が番号付きリストなら、定理名、注記と最初の番号を同じ行に置く。
折り返しはリストの左余白にそろえる。例えば `\enumerate(label="(a)", margin=2)`
は、斜体の定理で番号も斜体になる。`upright=true` を加えると番号だけ立体に戻る。
この検査では注記の有無と両方の書体について、元の TeX、直接出力、再出力した
TeX の各文字の位置を比べる。

和文の列挙項目でも、本文中の英単語は分綴の候補になる。欧文だけの節見出しでは
右側をそろえずに組む場合も、収まる範囲で単語間の空きを縮める。

単段の jsarticle の概要では、行内数式を小さいサイズ用の字形で測る。
参照先が見つからない場合は、直接 PDF の疑問符を太字にし、式番号の括弧は
通常の太さに保つ。再出力した TeX には参照先のキーが残る。

証明が列挙で終わる場合は、最後の項に数式と続きの段落があっても、証明終了記号を
独立した行に置く。証明見出しの直後から始まる列挙は、最初の項に手動でラベルを
付けても、見出しを共有する場合の間隔を使う。

証明の冒頭に置いた空きや `\noindent()` は見出しだけの行を作らない。定理の中で
列挙を閉じて節見出しに移るときは、列挙と定理の末尾の空きの大きい方を使う。
定理の後に通常の段落を始める場合は、その段落の `parskip` が加わる。説明リストの
項目名は、本文の行を両端揃えにするときも自然な幅を保つ。

和文の章題が折り返すときは `\Huge` の行送り（標準で33 TeX ポイント）を使う。
jsclasses の `jot` は別行数式の行間に加えて、式内の `aligned`、`split`、`gathered`
にも効く。たとえば `jsarticle(jot=4.2, manuscript::get())` では、既定の3ポイント
から各行間が1.2ポイントずつ広がる。

TeX の `\left[x\right]^2` は `lr([x])^2` と書く。括弧が低くても左右を含む
式全体に肩を付け、TeX にも伸縮の指定を残す。`[x]^2` では閉じ括弧に肩が付く。
移行時に通常の括弧を `fixed` で囲むかを判断するときは、引数なしの
マクロの定義内の肩も数える。呼び出しは展開せず名前を残す。

単段の jsclasses では、定理末尾の数式と定理自体の下の空きが重なると、
大きい方を節見出しの前に残す。数式の空きが列挙の固定の空きに置き換わった
箇所では、元の数式の空きを改ページ時の縮み量に数えない。見出し直後の
列挙は開始時の空きを足さず、終了時の空きは通常どおり使う。

講義用の固定ページで、たとえば `custom=true` と `display_spacing=(7, 2, 1)` を
指定すると、明示した改ページまでの内容が少し長いときに、通常の別行数式の
前後を最大1ポイントずつ縮める。固定の短い空きは保つ。数式でページが終わる
場合は、式の下の空きを含める位置と、その直前の改ページ候補を区別する。
数式の空きだけでは収まらないときは、従来の固定ページ用の行間調整を使う。

表題を表の上に置いた場合は、表題下の空き（標準で5 TeX ポイント）を使う。
本文中に挿入した図表に続く定理や証明には、それぞれの開始時の空きを残す。
位置を固定した `[H]` の図表では、図表の下の空きと開始時の空きの大きい方を使う。
ページ上部に回した図表は自然な高さで本文の領域を確保する。図表と本文の
間の空きの縮みは、改ページの位置を決めた後の高さ調整でのみ使う。

単段で次ページの上端に送った図表の直後に `\newpage()` があると、次ページで
図表の下から本文が始まる。`\clearpage()` では図表を先に出し、本文はその次の
ページから始まる。単独の図表だけを送ったページでは上下の余白を等分する。

本文中に置いた図表の直後の別行数式では、図表直前の本文の長さと深さを引き継ぐ。
新しい段落から始まる数式は、先に空の行を置く。可換図の基準線は、行が一つなら
その行の文字の基準線、複数なら行列の中央になる。図の説明までの距離には、
基準線より下にはみ出す矢印のラベルなどの深さも含める。

標準の和文組版では、定理直前の `\smallskip()`、`\medskip()`、`\bigskip()` の
前後を別々の改ページ候補として比べる。空きを入れた後の候補には、直前の行の
ベースラインより下の深さと、空きの伸縮を含める。参照用ラベルがあるときは、
定理の上の余白を入れた後も候補になる。

```sh
YUMARK_FONTS=/path/to/fonts YULANG=/path/to/yulang python3 -B tools/check-yumark-jsarticle.py
```

この検査は upLaTeX、dvipdfmx、mutool を使う。0em と 2em の組で、
同じ語の分綴、行送りと再出力 TeX の指定を照合する。
ページ末に分綴が来る場合について、許可、禁止、段落先頭行のペナルティを
加えると禁止になる境界の前後で、各行の所属ページとベースラインを比べる。

## 著者ごとに柱の略名を指定する

AMS 論文では、著者の人数分だけ `\author` を書く。
略名は省略できる。次の例では Bob East だけが柱でもそのままの名前になる。

```text
\author(short="A. West"){Alice West}

\author: Bob East

\author(short="C. Hill"){Carla Hill}
```

表題の下では三人を一つの段落に組み、最後の氏名の直前に置いた AND は氏名と同じ行に残す。
偶数ページの柱は A. WEST, BOB EAST, AND C. HILL になる。
柱とページ番号が重なる場合に限り、内蔵の組版処理は柱の文字を縮める。
元の 75% でも入らない場合は末尾を省略する。LaTeX へは三つの `\author` を書き出し、
指定された名前をそのまま渡す。LaTeX 側でも長い柱を避けたい場合は `short` で調整する。

## 図表の説明文とその間隔

`amsart` は1行の説明文を中央に置き、複数行の説明文は左右を字下げする。
ラベルと番号の後にピリオドと半角の空きを置く。末尾の負のカーンを使って
改行候補を探し、複数行のときだけ最後の行を通常の幅で組み直す。

```text
amsart(caption_indent=18.5, above_caption_skip=7.5,
       below_caption_skip=6, manuscript::get())
```

| 設定 | TeX の寸法 | 初期値 | 適用箇所 |
| --- | --- | ---: | --- |
| `caption_indent` | `\captionindent` | 36 pt | 複数行の説明文の左右それぞれ |
| `above_caption_skip` | `\abovecaptionskip` | 12 pt | 図の説明文の直前 |
| `below_caption_skip` | `\belowcaptionskip` | 12 pt | 表の説明文の直後 |

各値は 0〜120 TeX pt で、左右の字下げの合計は本文の幅より小さくする。
クラスの初期値を変えた寸法だけが `\setlength` として LaTeX に渡る。
指定した間隔に加え、図の直後の1行の説明文では前後の行の高さから行間を求める。
複数行の説明文や背の高い表との間には TeX の `\lineskip` 相当の空きも入る。
`figure_block` と `table_block` は収まる大きさなら説明文と同じページに置く。
大きな表は行の境界を使ってページを分ける。LaTeX への出力時には配置指定を保つ。

AMS の TeX 式改ページでは、図表の配置も選べる。

| 配置 | 本文の扱い |
| --- | --- |
| `place="htbp"` | 本文中で収まらない図表を次ページの上部に置き、前ページの残りを後続の本文で埋める |
| `place="t"` | 図表を同じページの本文より上に置けるか調べる |
| `place="H"` | 原稿に書いた順を保つ。LaTeX には float パッケージを付ける |

下端や図表だけのページへの送り方は LaTeX と異なることがある。
明示した改ページ、脚注の参照行、繰り返す表頭などをまたぐ移動は行わない。
Yumark 式の改ページでは本文と図表の順を保つ。

### 本文と図表、図表どうしの間隔

本文中での図表の前後を 8 pt に固定し、ページ上部の図表から本文までを
10 pt、上部に続けて置く複数の図表の間を 4 pt にするときは、次のように書く。

```text
amsart(in_text_sep=8, text_float_sep=10, float_sep=4, manuscript::get())
```

| 引数 | 対応するレジスター | AMS の標準値 |
| --- | --- | --- |
| `in_text_sep` | `\intextsep` | 12 pt、伸び 6 pt、縮み 4 pt |
| `text_float_sep` | `\textfloatsep` | 15 pt、伸び 8 pt、縮み 5 pt |
| `float_sep` | `\floatsep` | 12 pt、伸び 6 pt、縮み 4 pt |

どの引数も 0〜120 TeX pt。省略または `-1` でクラスの値を使う。
明示すると自然長が標準と同じでも固定長の `\setlength` を出力する。
本文中の余白は省略時だけ改ページの際に伸縮させる。上部の図表は別の箱で組み、
その後の本文の最初の行には通常の `\topskip` を適用する。

### 図の座標と線幅

`sketch` の既定の座標は右と上が正で、単位は cm。線幅は TeX pt を使う。
ラベルのない線画も本文中に領域を取り、色や太さを変えて再編集できる。

```text
\figure_block(place="htbp"):
    \sketch:
        \segment((0, 0), (4, 0))

        \segment((0, 0), (0, 3))

        \segment((0, 3), (4, 0))

    \figcaption(ref="fig_triangle"):
        A right triangle.
```

`std::mark::sketch::{*, sketch, segment}` を読み込んで使う。
この例の1本目は LaTeX で `\draw (0,0) -- (4,0);` になる。
`jsarticle` のクラス倍率は書き出す前に物理寸法から除く。
固定した枠のある図や節点を参照する図では、基準点の座標を bp で記録する。
接続線のラベルは `\on_connector(side="left", 1)` のように、
接続線の番号と `left`、`right`、`above`、`below`、`center` を指定できる。
ベジェ曲線は PGF と同じく、制御点が曲線の外側にあっても図の領域に含める。

`\pin(circle=true, min_width=0.8, (0, 1.8))[$ a $]` は最小直径 8 mm の円で、
線幅の既定値は 0.4 TeX pt。余白を含むラベルの対角線が長ければ円も大きくなる。
座標の倍率は最小直径に掛けない。斜めの接続線も円周で止まり、
TeX では TikZ の `circle` を使う。`stealth=true` は PGF の小文字の `stealth` に対応する。

## AMS の引用段落

`quote` はその文書の番号付きリストから測った左右の余白を、
`quotation` は左右に 36 TeX pt の余白をとる。2 段落目から本文の字下げを使う。
先頭に置く大きさの指定は引用内の最初の行から行送りにも反映される。

```text
\quote(size="small"):
    \code("projects/volume-one/notes/")\newline()\code("circle_study_2026-01-09.tex")

\noindent()

The same argument works for the second interval.
```

引用直後から同じ段落を続けるときは `\noindent()` を使う。
LaTeX では `quote`、`quotation` の環境と、局所的な `\small`、`\texttt` に戻る。
アンダースコアも等幅の字として組めるよう、その場合は T1 の Latin Modern を使う。

## 定理と定義で番号を共有する

同じ節で「Definition 1.1」「Lemma 1.2」「Theorem 1.3」と通し番号を振り、
参照でもそれぞれの呼び名を使うには、共通の系列名を指定し、別名を持つ側に
`alias` を付ける。本文の `\Cref:interval;` は「Definition 1.1」を指す。

```text
my theorem = newtheorem("Theorem", "theorem", "section")
my definition = newtheorem(style="definition", alias="definition", "Definition", "theorem", "section")
my lemma = newtheorem(alias="lemma", "Lemma", "theorem", "section")
```

本文では `\definition(ref="interval"):` の下に字下げして定義を書く。
`alias` を省くと参照でも系列名を共有する。LaTeX 出力では
`\newaliascnt` と `\aliascntresetthe` で別名を宣言する。

和文の `jsarticle`、`jsbook`、`jsreport` で、通し番号を共有する定理と命題の
どちらからも式番号を振り直すには、`equations` に共通の系列名を指定する。
英字の接頭辞は `std::mark::print` の `counter_prefix` で、最初の使用前に系列ごとに一度だけ指定する。

```text
my claim = newtheorem("命題", "claims", "document")
my result = newtheorem("定理", "claims", "document")
jsarticle(equations="claims", manuscript::get())
...

\counter_prefix("claims", "P")

\ref_name("claims", "証明項目")

\claim(ref="first"):
    主張。

$$:identity
x = x
$$

\result(ref="second"):
    結論。
```

見出しは「命題 P1」「定理 P2」、`\Cref:first;` は「証明項目 P1」になる。
`identity` の番号は (P1.1)。命題の外でもその番号が親になり、
次の定理では (P2.1) から始まる。接頭辞と式番号の親はそれぞれ単独でも使える。
LaTeX では共通の定理環境を宣言してから、`\renewcommand` と `\numberwithin` を出力する。

AMS の証明や定理を閉じた直後に別行数式を置くと、TeX と同様に新しい段落が始まる。
たとえば次の式は証明の外にあり、証明後の空きと段落先頭の空行を両方取る。
式を証明に含めるときは式も本文と同じだけ字下げする。

```text
\proof:
    Every real square is nonnegative.

$$ y^2 >= 0 $$
```

通常の本文に続く別行数式は、前の文と同じ段落に属する。TeX で数式の前に
空行または `\par` を入れた場合は、Yumark の式の前に
`\new_paragraph()` を置く。直接 PDF では新しい段落の空の先頭行も
行送りに含め、LaTeX に戻すと式の前に空行を出力する。

```text
First consider the following identity.

\new_paragraph()

$$ x^2 + y^2 = 1 $$
```

## 手書きの参考文献をそろえる

`std::mark::print::*` を読み込んだ AMS 論文では、手書きの文献も本文より
小さい書体で組み、番号を右にそろえる。2行目以降は文献の本文と同じ位置から始まる。

```text
\reference_list(widest="99", "References"):
    \bibitem("intervals", "1")A. Writer, Open intervals, 2026.

    \bibitem("maps", "2")B. Writer, Open maps, 2026.
```

`widest` は番号欄の幅を測るための見本で、この例では2桁分を先に確保する。
省略すると、文字数が最も多いラベルを使う。LaTeX 出力では
`\begin{thebibliography}{99}` と `\bibitem` に戻る。

標準の `article` と `xearticle` では、`\reference_section` に並べた `\bibitem` を
本文と同じサイズのリストとして組む。番号と文献本文の間隔は文書の標準書体の
0.5 em で、長い文献は2行目以降も本文の開始位置にそろう。
`itemsep` や `itemsep_lines` を指定したときも、リスト内の段落間隔
（`\parsep`）は残る。

## 引用の注記に数式を書く

`std::mark::bibliography::*` を使う和文・欧文のどちらでも、注記を引用の内側に置ける。
例えば `\cite[Lemma~4.4]{book}` は `\bib_at("book", "Lemma 4.4")` に変換する。
`~` に相当する空白は行を分けない。
`\bib_at("book", "Chapter 3")` は文字列だけの注記に使う。
分数などを含む注記は次のように書く。

```text
See \bib_note("book")[Section 3$ frac(1,2) $.20, pp. 143--144].
```

式を直しても引用先は同じ文献のまま残る。LaTeX に書き出すときは
`\cite[Section 3$ \frac{1}{2} $.20, pp. 143--144]{book}` のように、
注記を任意引数に戻す。複数の文献をまとめた引用や未対応の命令を含む注記は別に扱う。

## AMS の行分割と改ページを照合する

同じ内容で独立に組版できる、信頼できる `amsart` の TeX と Yumark を用意する。
リポジトリのルートで次を実行する。TeX Live、MuPDF の `mutool`、Yumark 用のフォントが必要となる。

```sh
cargo build --locked -p yu-core --bin yulang --features syntax,layout-trace
YUMARK_FONTS=/path/to/fonts python3 tools/tex-layout/ams_trace.py paper.tex paper.yu \
  --yulang target/debug/yulang --out report.json --check --tolerance 1
python3 -B tools/tex-layout/test_ams_trace.py
YUMARK_FONTS=/path/to/fonts YULANG=target/debug/yulang python3 -B tools/check-yumark-ams-pagination.py --optical
```

最後の検査は段落の改ページと基準線を比較する。追加の `--optical` では8〜12 pt の各サイズで、
題名・著者・柱・ノンブル・見出しを含め、行と英数字の位置が0.5 bp 以内で合うかを検査する。
さらに上下極限、帰納極限、射影極限を含む4行の整列式を3組並べて、添字と直後の段落の位置も比べる。
通常配布する Latin Modern の各サイズの書体が必要となる。
図表の検査では TikZ で描いた図と文字ラベルのない `sketch` の線の端点・太さを
比較し、表の上下に説明文を置いた場合の各行も照合する。

`ams_trace.py` は二つの原稿を別々の一時ディレクトリにコピーする。TeX は元のディレクトリも入力の探索先に含め、
シェル実行を無効にして2回組版する。Yumark には原稿の隣にある PDF や対応表を渡さない。
通常のビルドでは計測処理を取り除く。計測用ビルドでも `YUMARK_TRACE_AMS=1` のときだけ記録する。

出力先には新しいファイルを指定する。`tex.inputs` で読み込んだクラスや TFM の版をハッシュで照合できる。
`tex.pages` は出力された箱、伸縮する空きと改ページ候補、`native.rows` は描画した行と字形ごとの幅、
`native.method` は使われた改ページ処理、`native.candidates` は TeX 式でのページごとの
候補を収録する。長い原稿では記録が大きくなる。
座標は PDF ポイント、`tex.settings` の文字列は TeX が報告した単位のまま扱う。

`summary.first_break` は行末やページの最初の違い、`first` は座標も含む最初の違いを示す。
`--check` は用紙寸法、ページ数、行の英数字列、同じ行の各文字の開始位置を検査する。
正規化では大文字小文字を区別せず、句読点、空白、数式記号等を除く。図や罫線の比較は含まない。
行の対応が崩れたときはその行を位置の分母から外し、`matching` と `lines` の差に計上する。

### 和文のページ内の伸縮を調べる

同じ計測用ビルドで、一段組の `jsarticle` などの改ページ候補を調べられる。

```sh
YUMARK_TRACE_JS=1 target/debug/yulang paper.yu -o paper.pdf 2>layout.log
```

標準エラーの `YUMARK_JS ` に続く JSON を使う。ページ参照の解決などで複数回組み直した場合は、
図表の移動を試すときは、最後の `page-plan` の直前にある `page-search` から採用したページ配置を読む。
`page-plan` がなければ最後の `page-search` を使う。その前に出力される `break` は本文の行分割で、
`natural` と `target` は自然幅と目標幅、`stretch` と `shrink` は伸縮量、`ratio` は調整の割合を示す。
`clusters` の各要素は段落内の UTF-8 バイト位置と、その位置での幅、伸び、縮みの順。寸法は PDF ポイントで表す。
`candidate` は各行までの高さ `total`、その直前の空きの縮み量の上限 `minus`、
ページでの上限の累計 `shrink` を PDF ポイントで記録する。`cost` は通常の改ページ候補のペナルティと評価値、
`chosen` は採用した範囲と必要な縮み `need`、縮める割合 `ratio`（負）を示す。
実際に描いた行の位置は `row` の `x` と `y` で照合する。ログには本文を記録しない。

## 取り込みと編集

`yumark_canvas --tex-document` は標準入力から JSON を 1 行受け取り、変換結果の `source` と元の範囲を記録した `map` を返す。使い方は [移行の検査](../check-yumark-migration.py) を参照。例えば次の式は、行列のセル、分数の引数、分子内のコンマを別々に保持する。

```tex
\begin{bmatrix}x&\vec v\\0&\frac{a,b}{c}\end{bmatrix}
```

```text
bmat(x,arrow(v); 0,frac(a","b,c))
```

`big(angle.l)` などの大きさを指定した括弧や `cancel(x)` は数式内で使える。数式の構文とアプリから渡すレイアウト指定は、既存の文書値と描画の辞書に変換する。核の評価規則は変わらない。

[Fuzukue の変換処理](https://github.com/momota1029/fuzukue/blob/main/docs/experiments/project-dialogue.md) は前文、独自マクロ、書体、段組み、図表、スライドを読み取り、和文記事の `js-v1` とスライドの `slide-v1` を含む原稿を生成する。ここでの組版処理はそれらを読み取る。元の PDF があるときの位置合わせは、対応する原稿と組版にだけ適用する。対応しない構文の確認には元の TeX と対応表を保管する。

欧文の人名に使う `M{\"u}ller`、`Erd\H{o}s`、`Garc\'{\i}a` は本文や見出しで Müller、Erdős、García に変換する。利用者が再定義した命令と数式の中には、この文字変換を適用しない。

原稿内で参照先が一つに決まらない `\ref`、`\eqref`、`\pageref`、`\autoref` は、単純なキーなら元の命令名とキーを `\missing("eqref","eq:bound")` のように保持する。組版結果は `??` または `(??)` となる。該当項目に `unresolved label` を記録し、キーの一覧は `map.unresolved_references` にまとめる。参照先を追加した場合は原稿を再変換するか、その箇所を新しい参照に差し替える。生成した識別子と衝突する未解決のキーには LaTeX 出力時に `yu:pending:` を付ける。

Beamer の `[label=key]` またはフレームタイトルに隣接する `\label{key}` は、スライド冒頭の `\slide_label("frm_key")` に対応する。`\ref` はフレーム番号、`\pageref` はそのフレームの最初の PDF ページ番号になる。`\pause()` を増減するとページ番号とリンクの行き先が変わる。

フレーム内で変換できた `equation` には、たとえば `\label{eq:item}` から `eq_item` のような名前を付ける。式の先頭・末尾の `\label` と生成名の対応は各フレームの `equations` に残す。後続のフレームへの参照にも対応し、式番号のみ、括弧付き、ページ番号を区別する。重複キーや変換に失敗した式には参照を結び付けない。

### 見出しと文字の大きさ

`yumark_canvas --tex-document` は、通常の節を `#`、数式を含む節を
`\section_title(numbered=true)[…]` として取り込む。たとえば
`\subsection{The plane $X$}` に `\label{sec:plane}` を付けた小節は
`\subsection_title(numbered=true, ref="sec_plane")[The plane $ X $]` になる。
`--tex-draft` でこの小節だけを指定した場合は、それが先頭の節なので
`\section_title` に変わる。対応表の式の位置は元のファイルの先頭から数える。
変換できない命令が題に含まれる場合は、題をひとまとまりで原文のまま残す。

`\section_title[補足]` は番号なしの見出しを作る。
`\section_title(toc=true)[補足]` は同じ題を目次にも明示的に追加する。
目次の表記だけを短くする場合は `\section_title(toc_title="補足")[第1章の補足]` と書く。
LaTeX への出力では `\section*` と `\addcontentsline{toc}{section}{...}` に分ける。
`amsart` が番号なしの節を自動で目次に載せる場合、さらに明示的に追加すれば TeX と同様に二つの項目になる。

`amsart(size=11, ...)` の `\small[例]` は 10 ポイント、`\large[例]` は 12 ポイントになる。
入れ子でも基準はクラスの本文サイズとする。
`\code("WiWi")` は周囲の大きさに合わせ、等幅の Latin Modern Mono を使う。
書体一式には `lmmono8-regular.otf`、`lmmono9-regular.otf`、
`lmmono10-regular.otf`、`lmmono12-regular.otf` を含める。

## 編集後の LaTeX 出力

Beamer では、エディターで組版が成功した版の `beamer-v1`・`slide-v1` 指示と、その版を書き出す際の段落の指示を照合する。一致したときは、段組みや折り返しの後の位置を PDF ポイントで `\yuAt` に渡す。段階表示、色、文字サイズ、上下の帯、ブロックの背景を保持し、本文と数式は TeX で編集できる。
行ごとに位置を決めるため、書き出した TeX で長さを変えても次の行へ自動的に流れない。大きな編集には原稿を再組版してから書き出す。フォントを使わない単独の書き出しや、行との対応を確定できない段落には通常の Beamer 組版を使う。書体の有無、複数行の式、画像の位置で差が生じる場合がある。

`js-v1` で取り込んだ記事・報告書・書籍は、編集後にそれぞれ `article`、`report`、`book` として出力する。
表題と著者欄の行送り、段組み、章と節、前付・本文・後付、付録、段替えと改ページの区別を反映する。
定理類は見出しの名前とカウンターの共有関係を別々に保持する。本文と数式の文字サイズは原稿の指定を使う。
書籍や報告書の白紙ページに `emptypage`、独立した表紙の縦位置に `etoolbox`、
箇条書きのラベル・開始番号に `enumitem` を使う。
jsclasses の見出しは本文や数式のフォントを変えずに拡大する。
横罫線は `\hrule`、単独の式と同じ行に置く証明終了記号は `\qedhere` として出力する。

取り込んだ和文原稿を編集した後、表は `tabular` または `longtable`、図は `tikzpicture` として書き出す。
一段組の `longtable` は行の境界で改ページする。共通の列見出しを一度編集すると、続きの各ページにも同じ内容が載る。
表題と参照ラベルは先頭に一度だけ出力する。先頭ページと続きで異なる見出し、結合セル、独自のページ末尾の処理は変換後に確認する。
組版指定の末尾の `long-l`、`long-c`、`long-r` は左寄せ、中央、右寄せを表す。`long-c:2` は中央寄せで先頭 2 行を繰り返す。
繰り返す行数は 1〜64 で、データ行を少なくとも 1 行含める。これらは既存の組版用の値で、言語の評価規則には変更がない。
セル内の段落、罫線、ラベル、可換図式の矢印には PDF 組版と共通の寸法と構造を用いる。
図形の座標は PDF ポイントで、元の図のあるページの座標を参照しない。
罫線の指示、端点、節点の位置や行数を読み取れない場合は書き出し時にエラーを返す。
和文の出力は XeLaTeX 用。原稿が指定した IPAexMincho を使えない場合は原ノ味に切り替える。
キャプションや改ページの位置、曲線や矢の形には差が残る。元のコメントやマクロ定義は元原稿で参照する。

## 寸法表の再生成

`metrics.py` は TeX Live の `kpsewhich` を使って Computer Modern、Euler Fraktur、RSFS、newtx の TFM を読み、数式と欧文の寸法表を再生成する。newtx の検算には `ntxmi`、`ntxsy`（いずれも本文・7pt・5pt 用）と `ntxmia` が必要になる。通常のビルドには生成済みの表を使う。

本文の `¼`、`½`、`¾` は Computer Modern と Latin Modern の TS1 の寸法を別々に読む。
Computer Modern の直接出力では `txrfract.mf` の上下の寸法に合わせて小さい数字と横線を組み合わせる。
元の分数の輪郭とは差がある。Latin Modern は斜線を持つ字形を使う。

TeX 原稿の `cal(X)`、`scr(X)`、`frak(X)` にはそれぞれ別の寸法を使う。
`scr` は RSFS の 10・7・5 ポイント用の寸法と STIX Two Math の字形を組み合わせる。
`frak` は Euler Fraktur の寸法と本文の数式フォントを使う。実際の字形は元の TeX と異なる。
数式中のコンマ、ピリオド、斜線の前後は文字の組み合わせと添字の大きさに応じて調整する。
Computer Modern の行内数式では、単一の文字に付けた一段の添字を測るとき、
`sigma_(a,i,n)` のように複数の文字が続いても丸める前の TFM の幅を合計する。
下付きだけなら基底のイタリック補正を引き、上付きだけなら残す。

Beamer の `-newtx` 指定では欧文・ギリシャ文字と一部の記号に newtxmath の寸法を使う。字形は STIX Two Math なので、輪郭や対応外の記号まで同じになるわけではない。STIX Two Math を利用できない場合は通常の数式書体で組む。

標準 Beamer の `classic=true` と `slide_font(math="sansmath")` の組合せでは、
英字変数、数字、演算子名、太字を CMSSI、CMSS、CMSSBX の TFM で測る。
直接出力の字形は対応する Latin Modern Sans を使う。TeX に戻すと
Beamer が標準で行う数式書体の置換を保つ。

検算する場合は出力先を分けられる。

```sh
python3 -B tools/tex-layout/metrics.py target/tex-tables
for f in examples/math_pdf/measure/tex_metrics.rs examples/math_pdf/measure/newtx.rs \
         examples/math_pdf/texts/stock_sans.rs src/typeset/pdf/mixed/latin/widths.rs \
         src/typeset/pdf/mixed/latin/lmodern.rs src/typeset/pdf/mixed/latin/extended/data.rs
do
    cmp "target/tex-tables/$f" "crates/yu-core/$f"
done
```

`ams_symbols.py` は任意の補助書体を生成する。Python の fontTools、TeX Live の `msam10.pfb`、配布元のライセンス文が必要となる。生成した書体を配布するときは同時に出力される `FuzukueSymbols-OFL.txt` を添付する。

TeX の段落が行内数式だけのとき、移行先では `\in_text[$ x_i $]` として本文の位置と文字サイズを保つ。対応表では数式の範囲に外側の `\in_text` を含めない。独立した数式は引き続き `$$ … $$` で表す。

`\left|x\right|` は `lr(| x |)` に移し、短い式でも伸縮の指定と添字の範囲を保つ。例えば `limits("sup") lr(| x |)` は記号の前に細い空きが入る。`\lvert x\rvert` に対応する `abs(x)` は演算子の直後に空きを入れない。高さのある中身を固定の縦線で囲むには `fixed(| frac(a,b) |)` を使う。

配布版の `ams_symbols.py --subscripts --math` は、配布用フォルダの `LiberationSans-Regular.ttf` から下付き文字を、TeX Live の `amsfonts/cm` からサイズ別の Computer Modern 数式字形を取り込む。下付き文字には同じフォルダの `Liberation-LICENSE.txt` も必要となる。補助書体 `FuzukueSymbols-Regular.otf` と、両書体のライセンスを収録した `FuzukueSymbols-OFL.txt` は一緒に配布する。
拡大用の括弧・積分・総和などには同じ配布元の `cmex10` と、利用できる場合は `cmextra` の `cmex7`〜`cmex9` を使う。直接 PDF とプレビューでは、4 段階の字形を超える括弧や根号を TeX の部品から組み立てる。丸括弧は中央を 0.6 em ずつ、波括弧は中央の上下を 0.3 em ずつ伸ばす。根号の横棒は上部の部品の右端から始まる。部品が一つでも不足する場合は記号全体に従来の MATH 書体を使う。

原稿には例えば `sqrt(matrix(a; b; c; d))` と書く。組み立てた記号も PDF の文字列では一つの根号に対応する。和文の js 系では、添字内の分数線や根号の太さをページ拡大前の書体サイズから決める。添字で伸縮する括弧や根号は、本文サイズまでの通常字形を試してから、拡大用の書体に移る。行列の各セルは本文の数式サイズで組み、行列全体は添字の数式軸にそろえる。

補助書体 1.004 以降は、TeX Live に `amsfonts/symbols` と `amsfonts/euler` があれば、AMS 記号、黒板太字、フラクトゥールの 5・7・10 pt 用の字形も取り込む。例えば `sqrt(r_(bb(K))n slash 2)` の添字と `frak(g)` の本文では、それぞれの大きさに合う字形を使う。旧版の補助書体でも未収録の字形には従来の数式書体を使える。

根号の横棒は太さにかかわらず下端を根号に合わせる。jsclasses でも、添字に書いた `Big(bar)` や `bigg(paren.l)` は本文の数式サイズを基準にし、中の文字は添字のサイズを保つ。

別行数式の高さと深さは、ページ上で合計を一度だけ丸めてから基準線の上下に分ける。標準の AMS 論文では高い数式どうしの最小間隔に 1 TeX pt（約 0.9963 bp）を使う。

Computer Modern を使う AMS 論文、標準の `article`、jsclasses の別行数式では、TeX のフォントメトリックから文字の高さと深さを 100 万分の 1 em 単位で読み込む。横に並んだ根号や分数は、最も高い上端と最も深い下端を独立に選ぶ。総和記号の上下限では添字用の書体と実際のサイズ比を使う。横の空きだけを詰めて 1 行に収める場合も、元の上下の寸法を保つ。

jsclasses の数式では、同じ文字に付いた上下の添字の間を、文字のサイズに対応する数式用フォントの罫線 4 本分以上空ける。例えば `limits("inf")_(x in B^2_-)` の `B` が 7 pt のとき、上下の添字の最小間隔は約 1.36 TeX pt になる。上付きだけ、下付きだけの場合はこの調整を行わない。

行送りの検査では AMS の 8・10・12 pt で同じ式を繰り返し、最初と最後の基準線の間隔を原本、直接 PDF、再出力 TeX で比べる。

`TEX_SYMBOLS=/path/to/FuzukueSymbols-Regular.otf python3 -B tools/tex-layout/test_ams_symbols.py` で、サイズ別の字形の輪郭と横幅を TeX Live の元フォントと照合できる。

AMS 論文、標準の `article`（`japanese="ptex"` を含む）、jsclasses で Computer Modern を使うとき、プレビューと直接出力の PDF は数式の大きさに応じて 5・6・7・8・9・10・12 pt の字形を選ぶ。12 pt の記号用書体は TeX と同じく cmsy10 を拡大する。jsclasses で紙面を一括拡大するときは、拡大前の大きさで字形を選ぶ。`nomag` では実際の大きさを使う。補助書体の内部番号は原稿や PDF の選択テキストに書き込まない。旧版の補助書体や未収録の字形では、従来の数式書体を使う。

`article(japanese="ptex")` で和文と欧文が混ざる段落では、本文の欧文ローマン体にもこの補助書体の Computer Modern を使う。文字の位置を決めた後に字形を選ぶので、合字の元の文字列や単語間の空白を PDF から取り出せる。該当する字形がない場合は元の書体を使う。既に `--math` で生成した補助書体はそのまま使える。`lmodern=true` で指定した Latin Modern は置換しない。

本文幅を左右の余白から決めるときは、用紙と各余白を別々に TeX の内部単位 sp に変換する。和文の自動的な文字間の伸縮は境界ごとに丸め、明示的な空白の伸縮は行内で累積して丸める。文字幅を [TeX が切り捨てる処理](https://github.com/TeX-Live/texlive-source/blob/tags/texlive-2025.0/texk/web2c/tex.web#L10215-L10225) と [dvipdfmx が丸める処理](https://github.com/TeX-Live/texlive-source/blob/tags/texlive-2025.0/texk/dvipdfm-x/numbers.c#L130-L160) の差を、書体が変わる箇所や単独の数式文字の前後でも引き継ぐ。`tools/check-yumark-jsarticle.py` は upLaTeX の組版と直接出力の文字位置を照合する。`TEX_SYMBOLS` に配布用の補助書体を指定すると、欧文の書体と選択テキストも検査する。
