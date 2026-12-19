# 格子路の論文を Yumark と LuaLaTeX で組む

2026-12-19。[親原稿](../../../examples/yumark_paths/main.yu)と
[検算の章](../../../examples/yumark_paths/census.yu)を合わせて二ページ。
格子路の下の面積を転倒数として扱い、平均と分散を導く。文献は
[`refs.bib`](../../../examples/yumark_paths/refs.bib)から読む。
[Canfield・Janson・Zeilberger の Remark 1.1](https://arxiv.org/pdf/0908.2089#page=3)
を転倒数と長方形に収まる分割との対応の出典とした。
[LuaLaTeX 版](paths.tex)は同じ文章と数式を手で記述し、表には検算した値を入れた。

## 再現

リポジトリ直下で実行する。Python 3.10 以降、pypdf、MuPDF の `mutool`、TeX Live の
`kpsewhich`、STIX Two Math と原ノ味フォントが必要。`--latex` を付けると LuaLaTeX で
`jlreq`、`amsmath`、`luatexja-fontspec`、`unicode-math`、`hyperref` を使って二回組む。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --example math_pdf
out=target/yumark-paths
python3 -B tools/census/yumark_paths.py target/release/examples/math_pdf "$out" --latex
```

`yumark.pdf` と `article.html` が同じ原稿からの出力。`latex.pdf` が比較用で、
`compare.pdf` は左が Yumark、右が LuaLaTeX の原寸の見開きになる。
リンクの検査には個別の PDF を使う。見開きには注釈を複製しない。

ブラウザの検査には Node、Chromium、`wasm32-unknown-unknown`、ロックファイルに
対応する `wasm-bindgen` CLI を使う。`CHROMIUM` は実際の実行ファイルに合わせる。

```sh
npm ci --prefix web/playground
sh web/playground/scripts/build-preview.sh --precompile
CHROMIUM=/snap/bin/chromium node web/playground/scripts/check-preview-paths.mjs \
  target/yumark-preview.html target/yumark-paths
```

`yumark-preview.html` を開いて `paths.yumark.json` を読み込むと手元でも編集できる。
原稿ファイル形式の第 1 版が要求する見本の四つの章には空文字列を入れる。
実際の読み込みは `main.yu`、`census.yu`、`refs.bib` の三つで完結する。

## 紙面の比較

A4、横 42 字、38 行、本文 10 bp、行送り 17 bp。本文は原ノ味明朝、見出しは原ノ味角ゴシック、
数式は STIX Two Math。1 bp は 1/72 インチ。両方とも強制改ページを入れず、
二ページ目の本文は補題 3.1 から始まった。見出しの前後、柱、ノンブル、本文中の欧文には
それぞれの文書クラスの設定が残る。

`mutool draw -F stext` の等号の原点をページ左上基準で測った。行間の比較には
同じ列の等号の縦座標の差を使う。以下の値はこの見本での観測値である。

| 測った箇所（bp） | Yumark preview.3 | 論文クラスの調整後 | LuaLaTeX |
| --- | ---: | ---: | ---: |
| 式 (1.1) の左と右の等号の横位置 | 236.248、290.398 | 236.248、290.398 | 236.247、290.383 |
| 式 (2.1) の一行目から二行目 | 23.240 | 26.900 | 28.215 |
| 式 (2.1) の二行目から三行目 | 12.520 | 20.000 | 19.989 |
| 式 (2.1) の一行目から三行目 | 35.760 | 46.900 | 48.204 |
| 分散の導出の二行の間 | 23.880 | 24.880 | 24.699 |
| 検算の左と右の等号の横位置（一行目） | 208.003、259.473 | 208.003、259.473 | 207.986、259.452 |
| 検算の二行の間 | 21.340 | 25.440 | 26.429 |

変更前は式 (2.1) の各行の箱の間を一律 0.4 em 空けたため、背の低い行が詰まっていた。
調整後は各行に本文の行送り 17 bp 分の高さを確保し、行間に 3 bp を足す。
総和の添字のように、この高さを超える部分はその分だけ広がる。
式 (2.1) の上下で本文と数式の行の箱の間に残る空きは 2 bp ずつから 11 bp と 9 bp になった。
`math_pdf --map --flow` で出した配置の `top` と一つ前の行の `bottom` の差で確認した。

二組の列の位置は変わらず、分散の導出の等号には LuaLaTeX と約 0.61 bp の横差がある。
式番号は右端に二つ、証明末尾の □ も二つあり、□ の右端はどちらも本文右端の 507.64 bp だった。
改ページ位置は両版で同じである。見出し・表の前後の空きの差は残る。

## 回帰で確かめること

- [紙面の検査](../../../tools/census/yumark_paths.py)は、七歩のうち北へ進む三か所を
  選んで全 35 通りを列挙する。各北歩より後の歩数の合計から北同士の三組を引いた値が面積になる。
  原稿は最後の一歩で場合分けしている。二つの方法で得た度数を照合し、平均 6、偏差の二乗和 280、
  分散 8 を確かめる。参照 7 件の行き先のページと式 (1.1) への二つのリンクも照合する。
- 別の小原稿で、最初の行が短い三組、最後の右セルの省略、説明文、行列を含む導出を組む。
  組の間の 20 bp、等号と最後の左セルの位置、行ごとの番号と導出全体の番号を検査する。
- 低い式を三行ずつ書き、導出、通常の複数行式、`multline`、自動の折り返しの行送りを測る。
  `article` の 20 bp、`jlreq` で本文の行送りを 19 bp にしたときの 22 bp、
  英語の `amsmath` の 18 bp を検査する。低水準の `typeset` の同じ原稿は
  `v0.2.0-preview.3` の実行ファイルでも組み、調整後の出力と `cmp` で一致を確認した。
- [ブラウザの検査](../../../web/playground/scripts/check-preview-paths.mjs)はオフラインで
  HTML の参照、列の位置と 2 em の間隔を調べる。次に Wasm で原稿を開き、
  式 (1.1) の左右を入れ替えて描画し、元に戻す。最初と復元後の保存 PDF は
  ネイティブ版とバイト単位で一致し、入れ替え後だけ異なることを確認した。

## 実装側の検査

次の対象を実行した。Rust の 21 件、41 件、18 件と、外部の測定値を使う
[分数の比較](../yumark-amsmath.md) 1 件が通った。既存の `yumark_equations.py`、
`yumark_annotations.py`、`yumark_references.py` も通った。注記は IPAex 明朝・ゴシック、
参照は Asana Math と IPAex の指定を使う。別の書体での寸法や書体名の差は期待値に反映していない。

```sh
cargo test --locked -p yu-core --features syntax,pdf --lib typeset:: -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test yumark_chapters -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --example math_pdf -- --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
(cd lean && lake build --wfail && lake env lean --trust=0 Audit.lean)
```

`BoxPlacement.alignment_pair` と `BoxPlacement.display_strut` の依存公理は `propext`、`Classical.choice`、`Quot.sound`。
[組版の設計](../../design/yumark-typesetting.md)に配置の補題と実装の検査範囲を記した。
