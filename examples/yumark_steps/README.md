# 図と答えをあとから見せる

[日本語](main.yu)と[英語](en/main.yu)の発表例。最初のスライドでは問いを読み、図を重ねて、
最後に計算結果を見せる。次のスライドで、同じ時刻に測った条件を外したらどうなるかを考える。

```yu
use std::mark::format::*
use std::mark::slides::*

write_presentation manuscript::get()

...

\slide[木の高さ]{
高さ 1 m の棒の影が 2 m になるとき、影が 14 m の木の高さは何 m だろう。

\pause()

\place(x=424, y=92, width=236, height=172){高さと影の比は 1 対 2。}

\pause()

木の高さは 7 m と分かる。
}
```

`\pause()` はスライドの本文で、前後に空行を置いて使う。配置枠を後から見せるときも、
先に組んだ段落が動かないよう、最初の段階から枠の場所を空ける。重ねるだけの枠には
`wrap=false` を指定する。本文の先頭と末尾、連続する区切り、配置枠内の区切りは診断する。

## 手元で送る

[Playground のビルド環境](../../web/playground/README.md)を用意し、リポジトリのルートで
`sh web/playground/scripts/build-preview.sh --steps` を実行する。
`target/yumark-steps.html` を開くと、言語ごとの見本をオフラインで編集できる。
既に開いている Playground の Yumark モードでも、見本の原稿を `main.yu` に貼れば動く。
fuzukue では、対応する `yumark_canvas` と一緒に見本の `main.yu` を開く。

- ［一覧］で題名を選ぶと、そのスライドの最初の段階に移る。
- ［›］を押すごとに段階が一つ進む。最後の段階からは次のスライドへ進む。
- ［‹］で一つ前の段階に戻る。最初の段階からは前のスライドの最終段階に戻る。

## 書き出す

[通常のスライドと同じ書体](../yumark_slides/README.md)を用意する。
以下では `target/release/yulang` を使う。英語版の場合は入力ファイルを `en/main.yu` に替え、
TeX は `pdflatex` で組める。

```sh
cargo build --release -p yu-core --features syntax,pdf --bin yulang
target/release/yulang examples/yumark_steps/main.yu -o height.pdf
target/release/yulang examples/yumark_steps/main.yu -o height.pptx
target/release/yulang examples/yumark_steps/main.yu -o height.tex
xelatex -jobname=height-beamer -no-shell-escape -halt-on-error height.tex
xelatex -jobname=height-beamer -no-shell-escape -halt-on-error height.tex
```

PDF と PPTX は 3 段階と 1 段階を合わせて 4 ページになる。beamer は 2 個の frame に分かれ、
一つ目の frame の中で 3 段階を送る。`layout::here()` と `layout::pages()` を使う
`defer` は従来どおり TeX 出力の対象外。PDF、PPTX、プレビューでのスライド番号は
`1, 1, 1, 2`、総数はどの段階でも `2` となる。
