# Yumark の写像と集合の区切り

2026-12-24 JST。`f63b78db36` を起点にした `work/yumark-spacing-1224` で検査した。
対象は [数式の配置](../../lib/std/yumark/typeset.yu) と
[LaTeX への出力](../../crates/yu-core/examples/math_pdf/latex/math/symbols.rs)。

## 原稿と結果

`$f:X → Y$` の `:` に、amsmath の `\colon` に沿って前に 2 mu、後ろに 6 mu の空きを入れる。
`$brace.l x mid |x| = r brace.r$` の `mid` は関係記号 `∣` で、通常の数式では前後に
5 mu ずつ空ける。`|x|` の縦線は変えない。原稿の `:` から集合の意味を推測する処理はない。
集合の条件には原稿で明示的に `mid` を使う。

HTML 中の SVG でグリフの開始位置を比較した。単位は 1/1000 em。
Latin Modern Math で `f` の送りは 490、`:` と `∣` はともに 278 だった。

| 原稿 | 変更前 | 変更後 |
| --- | --- | --- |
| `f:X` と `f : X` | 0, 490, 768 | 0, 601, 1212 |
| `f mid X` | 0, 490, 768 | 0, 768, 1324 |
| `U_(1:k)` | 0, 750, 1148, 1374 | 0, 750, 1148, 1374 |
| `p:=1` | 0, 781, 1965 | 0, 781, 1965 |

`:=` は従来から一つの関係記号 `≔` である。`"..."` 内のテキストも別に組む。
出力する LaTeX では写像に `\colon`、集合の区切りに `\mid`、定義に `\coloneqq` を使う。
添字内では `:` のまま出力する。

## 再現

組版フォントを `YUMARK_FONTS` に置き、リポジトリ直下から実行する。

```sh
cargo build --locked --release -p yu-core --features syntax,pdf \
  --bin yulang --example math_pdf --example yumark_canvas
export PATH="${CARGO_TARGET_DIR:-$PWD/target}/release:${CARGO_TARGET_DIR:-$PWD/target}/release/examples:$PATH"
python3 -B tools/check-yumark-notation.py
cargo test --locked --release -p yu-core --features syntax,pdf --example math_pdf
```

[出力検査](../../tools/check-yumark-notation.py) は単独の字送りを先に測定し、
空きを足した位置が実際の SVG と一致することを検査する。変更前の組版器で位置の検査に失敗し、
変更後は通った。併せて、TeX を取り込んだ原稿の入口が `article(manuscript::get())`
になっていることを検査してから LaTeX 用に切り替えた。従来の入口を探していた検査は、
置き換えが起きず `out.tex` に PDF を出力していた。

`math_pdf` の通常テストは 144 件が成功。既定で除外される 5 件は別に確認した。
[LuaLaTeX との比較](yumark-amsmath.md) のログ、STIX Two Math、Latin Modern Math、
Harano Aji、Latin Modern の本文・サンセリフ、Liberation Sans を使用した。
`cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace` も成功した。

変更は既存の数式トークンの位置決めと出力に限る。Yulang の構文、核の計算規則、
型推論に変更はない。上記の検査はフォントの違いを超えた見た目の同一性や、
ブラウザが MathML を直接描画する場合の空きを保証しない。
