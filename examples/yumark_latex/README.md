# Yumark から LaTeX を書き出す

[main.yu](main.yu) は数式の前方参照、定理、脚注、文献を含む英文の例。
リポジトリのルートで次を実行する。Yulang が生成するのは `paper.tex` 一つで、
その後の二回の組版は LaTeX が相互参照を解決するために行う。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --bin yulang
target/release/yulang examples/yumark_latex/main.yu -o paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```

`-o` を省くと入力と同じディレクトリの `main.tex` に出力する。
通常の引数と標準出力はプログラムのために残る。
形式は原稿内で選ぶ。既存の論文で試すには、本文と文書の定義を保ったまま
`use std::mark::latex::*` を加え、書き手の呼び出しを一つ替える。

```yu
use std::mark::format::*
use std::mark::article::*
use std::mark::latex::*

write_latex manuscript::get()

...

\title: 二つの長さ

#:start 距離
辺の長さが $3$ と $4$ なら、斜辺の長さは $sqrt(3^2+4^2)$ となる。
```

## エンジンと提出前の確認

生成物の先頭に `% !TeX program = pdflatex` または `% !TeX program = xelatex` が入る。
和文では上のコマンドの `pdflatex` を `xelatex` に替える。
標準の TeX Live のパッケージに加え、和文では xeCJK と原ノ味を使う。
判定は出力中の仮名・漢字などによる。全 Unicode 文字とフォントの対応は保証しない。
著者名、数式の記号、図の注記に欠字がないか、ログと PDF の両方を見る。

[arXiv が対応する処理系](https://info.arxiv.org/help/faq/texlive.html)に合わせて二つの処理系を使う。
[TeX の提出手順](https://info.arxiv.org/help/submit_tex.html)も参照。
この例の検査ではファイルを新しいディレクトリへ単独で移して組版する。
実際の投稿、提出先の検査、投稿規程への適合判定は行わない。

## どこまで引き継ぐか

- 本文を一度実行する。見出し、リスト、脚注、定理、目次は LaTeX の構造になる。
  `article` の一段組みを出発点に、投稿先のクラス、書体、余白、番号を調整できる。
  改行、改ページ、図表の移動は LaTeX が決める。
- 数式を amsmath の式に変換する。式全体の番号、枝番号、行のラベル、前方参照も扱う。
  キーに特殊文字がある場合は衝突しない識別子に変える。
- `drawing` と `sketch` は TikZ、`grid` は tabular にする。
  図表の本文が単独のパネルなら表題と一緒に figure または table にする。
  段抜きの指定は `figure*` または `table*` になる。
- 引用した文献を初出順に `thebibliography` へ入れる。変換後に .bib を読み直す必要はない。
  組版時の個別の引用記号、色、行間、glue の優先度、独自の番号飾りは再現しない。
- 本文に含まれる TeX の特殊文字はエスケープする。未対応の MathML、
  ページ確定後の再計算を要する `defer`、未解決の名前は診断する。
  CLI 自身は TeX を実行しない。Yumark の原稿自体は通常の Yulang プログラムとして実行される。
  HTML とライブプレビューでは、同じ本文を論文の書式で表示する。

## 検査

```sh
python3 tools/census/yumark_latex.py target/release/yulang
```

英文の例と、[和文の二段組みの例](../yumark_journal/main.yu)の書き手を替えた原稿を使う。
pdfLaTeX、XeLaTeX、pdftotext が必要。出力名、ラベルと参照、図表、文献、
TeX の特殊文字、変換に失敗したときに既存の出力が保たれることを確認する。
