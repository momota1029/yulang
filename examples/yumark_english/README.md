# 英文の行末をそろえる

[灯台での観測記録](main.yu)を、本文 10 pt、行送り 14 pt、行幅 170 pt の小さなページに組む。
英文を囲むと、単語の途中で改行できる箇所が候補に加わる。

```yu
\language("en", exceptions=["light-house", "instruments"]){

On the first day our lighthouse keeper checks the instruments.

}
```

例外のハイフンは改行できる位置を示す。上の例では lighthouse を light と house の間でだけ
分けられる。instruments は途中で分けない。本文に書いた day-by-day のハイフンは原文に含まれる。

### 段落ごとに英語の分綴規則を選ぶ

文書全体では `amsart(hyphen_patterns="tex", manuscript::get())` のように指定する。
段落ごとの `patterns="auto"` は文書全体の辞書に従う。文書の `hyphen_patterns` も
`"auto"` なら行分割に従う。Yumark 式は従来の英語辞書、
TeX 式は Plain TeX の英語パターンを使う。`amsart` の TeX 式ではさらに
クラス固有の分綴位置を使う。改ページ方式を変えても分綴規則は変わらない。

```yu
\language("en", patterns="ams", exceptions=["Gaussian"]){

Every nonempty family contains a Gaussian measure.

}
```

この段落では `every` を `ev-ery` に分けられる。`nonempty` はそのまま保つ。
`Gaussian` は通常 `Gauss-ian` だが、例外に指定したので途中で分けない。
個別の `exceptions` はどの方式でも優先する。

| `patterns` | every | nonempty | Gaussian |
| --- | --- | --- | --- |
| `"yumark"` | every | non-empty | Gauss-ian |
| `"tex"` | ev-ery | nonempty | Gaus-sian |
| `"ams"` | ev-ery | nonempty | Gauss-ian |

この表のハイフンは改行候補を示す。実際に分けたときだけ PDF の行末に印字する。
HTML と LaTeX は出力先の分綴機能を使い、本文に自動の候補を書き込まない。

[標準書体](../yumark_slides/README.md)を用意し、リポジトリのルートで実行する。

```sh
cargo build --release -p yu-core --features syntax,pdf --bin yuami --example yumark_canvas
target/release/yuami examples/yumark_english/main.yu -o field.pdf
```

## XeLaTeX と同じ書体で比べる

```sh
python3 tools/census/yumark_english.py target/release/yuami target/release/examples/yumark_canvas
```

検査には Python の pypdf、Poppler の pdftotext と pdftoppm、TeX Live の kpsewhich、
XeLaTeX、fontspec、geometry、Latin Modern を使う。検査用の一時ディレクトリにだけ
Latin Modern Roman を用意し、両方で同じ本文、書体ファイル、行幅、行送り、例外指定を使う。
XeLaTeX では PDF の 1 pt に対応する 1 bp を単位にする。通常の出力は使う書体によって改行位置が変わる。

この 2 段落を比較した結果は両方で 10 行、段落内の 8 箇所すべてで改行位置が一致した。
2 段落目の compare は com と pare の間で分かれた。pdftotext の単語と断片の計 52 個の
矩形を照合すると、上端は一致し、左端の差は最大 0.94 pt だった。
Yumark では挿入したハイフンを輪郭で描くため、行末が com の行の文字の幅は 166.67 pt、
記号の送り 3.33 pt と合わせて 170 pt になる。

幅 60 pt の別の検査では photogrammetry を photo と grammetry の間で改行する。
原稿に photo-grammetry と書いた場合も、行末の見た目は同じになる。
行末を拡大して記号の描画を確かめ、PDF の文字情報、プレビューの選択範囲、原稿の位置情報の
三つで原文のハイフンだけが残ることを検査する。PDF 閲覧ソフトによってはコピー時に
改行や空白が加わったり、原文のハイフンも削除されたりする。
