# Yumark から LaTeX を書き出す

[main.yu](main.yu) は数式の前方参照、定理、脚注、文献を含む英文の例。
リポジトリのルートで次を実行する。Yuami が生成するのは `paper.tex` 一つで、
その後の二回の組版は LaTeX が相互参照を解決するために行う。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --bin yuami
target/release/yuami examples/yumark_latex/main.yu -o paper.tex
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

## 種類と番号を一緒に参照する

`use std::mark::print::*` を加えると、`\Cref:main;` で参照先の種類に応じた名前と
番号を出せる。英語で文中に置くときは小文字の `\cref:main;` を使う。
定理と補題が共通のカウンターを使う場合、名前はそのカウンターに従う。
例えば `\ref_name("theorem", "定理")` で定理の系列を「定理」と呼べる。
単数と複数で呼び方が異なる場合は `\ref_name("theorem", "result", plural="results")` とする。
文頭の呼び方を独立に指定するなら、さらに
`\ref_name("theorem", "Main result", plural="Main results", capital=true)` を置く。
前者は LaTeX の `\crefname`、後者は `\Crefname` に対応する。
片方だけ指定した場合、もう片方の先頭文字は自動で変換される。
このとき先頭文字と次の文字の間のカーニングも `cleveref` に合わせる。

`\Cref("second, first, third")` のように複数のラベルを書ける。
既定では種類ごとに番号を並べ、連続する 3 件以上を範囲で示す。
本文の前に `\ref_style(sort=false, compress=false)` を置くと入力順のまま列挙する。
`linked=true` は最初の番号のリンクに名前も含め、`full=true` は `eq.` などの省略をやめる。
LaTeX に書き出すと `cleveref` の命令になり、リストの全ラベルが入力順に残る。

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
  CLI 自身は TeX を実行しない。Yumark の原稿自体は通常の Yuami プログラムとして実行される。
  HTML とライブプレビューでは、同じ本文を論文の書式で表示する。

## エディターから利用する

ネイティブ版の [`yu_core::yumark`](../../crates/yu-core/src/yumark.rs) は
`yu-core` の `syntax` と `pdf` を有効にすると使える。書き出しだけなら書体ファイルは不要。
主原稿と同じ版の章・文献を、同じディレクトリを基準にしたパスで渡す。
未保存の原稿に `write_article` や `write_journal` があっても、明示的に TeX を得られる。
[スライド](../yumark_slides/README.md)なら beamer になる。

```rust
use std::{collections::HashMap, path::Path, sync::Arc};
use yu_core::yumark;

fn export(source: &str) -> Result<String, yumark::Problem> {
    let entry = Path::new("main.yu");
    let files = HashMap::from([(entry.to_owned(), Arc::from(source))]);
    yumark::latex(entry, &files)
}
```

この関数は渡されたファイル集合で原稿を実行して文字列を返す。保存先の選択と TeX の実行は呼び出し側に任せる。
組版処理は十分なスタックのある一つのスレッドで扱う。付属の `yumark_canvas` は 32 MiB を使う。

紙面も必要なら [Rust の利用例](../../crates/yu-core/tests/yumark_session.rs)のように
`Fonts` を渡して `Session` を作る。`build` には増加する版番号と変更したファイルだけを渡す。
削除は `None`。失敗した場合も次回の差分はその版から作る。直前の紙面は引き続き読めるが、
最新の版の組版が成功するまで PDF と TeX の書き出しはエラーになる。

ページ番号は 0 始まり、`Reveal` と `locate` の原稿位置は UTF-8 のバイト位置。
主原稿の式やコマンドを開いた後、`draft` にその範囲の文字列全体を渡すと、未完成でも組み直せる。
仮組版は同じ版に属する `defer` だけを実行し、新しい版や保存対象を作らない。
表示側は入力の世代を照合し、確定前の下書きがある間は書き出しを止める。
通常の本文の確定、式の展開・終了、関連ファイルの変更は新しい版の `build` に渡す。

## 検査

```sh
python3 tools/census/yumark_latex.py target/release/yuami
```

英文の例と、[和文の二段組みの例](../yumark_journal/main.yu)の書き手を替えた原稿を使う。
pdfLaTeX、XeLaTeX、pdftotext が必要。出力名、ラベルと参照、図表、文献、
TeX の特殊文字、変換に失敗したときに既存の出力が保たれることを確認する。
