# Yumark の数式を Latin Modern Math で組む

2026-12-19。PDF と HTML の既定の数式書体を Latin Modern Math とし、
Playground と VS Code の組版器にも同じファイルを同梱する。
括弧を伸ばす条件、添字の置き方、紙面の行分割は変更していない。

## 原稿から PDF と HTML を作る

リポジトリ直下から実行する。ネイティブ版は `YUMARK_FONTS` が指すディレクトリから
`latinmodern-math.otf`、`HaranoAjiMincho-Regular.otf`、
`HaranoAjiGothic-Medium.otf` を読む。明示したディレクトリに書体がない場合は、その書体を報告する。
変数が空または未設定なら `bin/yulang` に対して `share/yulang/fonts` を探し、
そこにない書体は `kpsewhich` で探す。
三ファイルを用意した場合、原稿の組版に TeX の実行環境は不要。

```sh
cargo build --locked --release -p yu-core --features syntax,pdf --example math_pdf
bin="${CARGO_TARGET_DIR:-target}/release/examples/math_pdf"
work=$(mktemp -d)
"$bin" --flow examples/yumark_blog/main.yu "$work/thread-art.pdf"
"$bin" --html examples/yumark_blog/main.yu "$work/thread-art.html"
```

`--flow` の短縮形は [標準の記号列](../../crates/yu-core/examples/math_pdf/fonts.rs)と
上記の書体を指定する。追加の記号、別の書体や複数の数式書体を使う場合は従来の
`--flow SOURCE OUTPUT SYMBOLS MATH BODY [--math FILE | --body FILE] ...` を使う。
`--map` と `--session` はどちらの指定方法でも使える。
糸かけの例で短縮形と書体を明示した PDF がバイト単位で一致することを確認した。

`math_pdf --html` は行内式、別行式、揃えた式の各セルを字形の輪郭と罫線を含む
SVG にする。色は本文の色を継承する。併記する MathML は視覚的に隠し、
SVG に `aria-hidden="true"` を付ける。閲覧に JavaScript と数式フォントの配布は不要。
数式書体がなければ MathML を表示する。字形や本文書体の不足などで個々の式が
組めなければその箇所だけ MathML を表示し、理由を標準エラーに出す。
不正な MathML、未定義の参照、原稿自体の失敗は従来どおりエラーになる。
`std::yumark::html` などで著者が直接作る HTML はこの出力処理を通らない。

## 18 式を比較する

追加で Node.js 22 以降、Chromium、LuaLaTeX、amsmath、unicode-math、mutool を使う。
KaTeX は比較スクリプトの開発用依存だけに含める。
Playwright の Chromium を使うときは次の `CHROMIUM` の指定を省略する。

```sh
npm ci --prefix web/playground
CHROMIUM="$(command -v chromium)" npm run --prefix web/playground check:math -- \
  "$(realpath "$bin")" "$work/comparison"
```

[比較スクリプト](../../web/playground/scripts/check-math.mjs)は
[分数・二項係数の14例](yumark-amsmath-fractions.yu)と糸かけの4例から、
`compare.html`、`compare.png`、`dimensions.json`、`samples.pdf` を作る。
[CI](../../.github/workflows/yumark-math.yml) は対象パスの main への push または
手動起動で画像、数値と PDF を保存する。LuaLaTeX には固定した検算式のみを渡す。

数値は順に幅、ベースラインより上の高さ、下の深さ。10 pt にそろえ、
Yumark は分割前の箱を記録した SVG の viewBox、LuaLaTeX は同じ書体の
`\hbox`、KaTeX 0.16.21 は付属の Web フォントを読み込んだ Chromium での
幅と strut（各部分の高さと深さを決める要素）を測る。単位は pt。

| 式 | Yumark | LuaLaTeX | KaTeX |
| --- | --- | --- | --- |
| 直線 `x/t + y/(1-t) = 1` | 61.91 / 11.19 / 6.97 | 61.914 / 11.19 / 6.97 | 61.916 / 11.076 / 7.693 |
| 包絡線 `sqrt(x) + sqrt(y) = 1` | 58.84 / 8.50 / 2.87 | 57.840 / 8.495 / 2.875 | 58.197 / 8.492 / 2.881 |
| 座標 `(t^2, (1-t)^2)` | 56.21 / 9.72 / 4.72 | 53.537 / 8.278 / 2.48 | 52.456 / 8.141 / 2.50 |
| 座標 `(1/4, 1/4)` | 27.67 / 9.72 / 4.72 | 24.993 / 8.588 / 3.45 | 24.028 / 8.45 / 3.45 |

分数・二項係数は [既存の検算](yumark-amsmath.md)と同じく、LuaLaTeX との差を
各寸法 0.02 pt 以下とする。42 個の最大差は 0.00433 pt。上の4例と KaTeX との
差は観測値として残す。ブラウザや書体が違う場合の一致や画素の一致は判定しない。

## 境界の検査

- Chromium のアクセシビリティツリーに18個の数式と分数・平方根の構造が残る。
  実際のスクリーンリーダーの読み方は未検査。
- 3 式の中央に未収録の字形を入れ、前後の SVG と中央の MathML、式番号を含む警告を検査。
  数式書体のない場合も検査する。和文入りの式を含む15セルで本文書体だけを外すと、
  和文入りの1セルだけが MathML になった。
- 図を含む原稿では図の SVG と数式の SVG を区別する。
  リンク先と原稿の範囲は SVG と MathML をまとめた要素に一度だけ置く。
  それに合わせて図の線分、式番号、題中の参照を検査するセレクターを更新した。
- [Asana Math の参照検査](../../tools/census/yumark_references.py)は
  `𝑥` の幅を 0.499 em に固定している。指定の Asana Math と IPAex で照合した。
  Latin Modern Math の `𝑥` は 0.572 em なのでこの固定値は流用できない。

## ファイル実行と既存の組版器の照合（2026-12-19）

```sh
cargo build --locked --release -p yu-core --features syntax,pdf --bin yulang --example math_pdf
cargo test --locked -p yu-core --features syntax,pdf --test cli_pdf -- --include-ignored
dir="${CARGO_TARGET_DIR:-target}/release"
work=$(mktemp -d)
for doc in yumark_blog yumark_article yumark_article/en yumark_sources yumark_defer yumark_packages
do
  src="examples/$doc/main.yu"
  "$dir/yulang" "$src" -o "$work/new.pdf" || exit 1
  "$dir/examples/math_pdf" --flow "$src" "$work/old.pdf" || exit 1
  cmp "$work/new.pdf" "$work/old.pdf" || exit 1
done
```

Linux x86-64 の release で6本ともバイト列が一致した。書体は別置きとし、
一時的なインストール先の `bin/yulang` と `share/yulang/fonts` に対し、空の
`YUMARK_FONTS` と `kpsewhich` のない PATH でも検査した。ブログの
`-- --metadata` では表題などの JSON を受け取り、PDF は作らない。
配布用バイナリ単体は 15,035,224 から 19,890,640 バイトになった。
書体3個は合計 11,917,024 バイト。配布アーカイブのサイズとは異なる。

## 和文と行内数式の境界（2026-12-19）

[和文組版の規則](../../spec/yumark.md)に合わせ、HTML でも PDF と同じ文字判定で、
接する和文側の 1/4 em を確保する。スタイルや原稿位置の切り替えは境界を消費しない。
上記の `check-math.mjs` で SVG と代替の MathML の両方について、直前直後の幅、
句読点・括弧・明示空白・英字の除外、折り返した行端で幅が 0 になることを調べる。

Chromium でブログ原稿をサイトのスタイルに合わせて表示した。本文 20 px の16か所は
同じ行なら 5 px、折り返した箇所は 0 px だった。別のブラウザでは未検査。
