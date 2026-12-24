# Yumark の HTML 出力と数式の選択

2026-12-24 JST、`511cc1c0ae`。Linux x86_64、Rust 1.100.1。
[配布手順](../../apps/yumark-app/web/README.md)に従い、
[以前のビルダー](2026-12-24-yumark-web.md)から Rust に移した処理を検査した。
ビルドと検査では Python と Node.js を使わない。配布物の操作にはブラウザの JavaScript を使う。

## 実行した検査

`YUMARK_FONTS` に組版用フォントのディレクトリ、`CHROMIUM` に Chromium 159.0.8154.58、
`WIZER` に Wizer 11.0.3 を指定した。Wasm の例には `wasm32-unknown-unknown` と
`wasm-bindgen` 0.2.130 も使用した。ルートで実行する。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo build --release --locked -p yu-core --features syntax,pdf --example math_pdf --bin yulang
cargo test --release --locked -p yu-core --features syntax,pdf --example math_pdf
cargo test --release --locked -p yumark-app
export MATH_PDF="${CARGO_TARGET_DIR:-$PWD/target}/release/examples/math_pdf"
cargo test --release --locked -p yumark-app --test yumark_web -- --ignored --test-threads=1
```

- 書式、依存グラフ、ワークスペースの検査は成功した。
  `math_pdf` の通常の検査は 146 件、`yumark-app` は 49 件成功した。
  環境を指定して別に実行したブラウザ検査 2 件も成功した。
- `math_pdf` で既定では実行しない 5 件も別途成功した。検査用のフォントフォルダには
  Liberation Sans と Latin Modern の追加の太さ・字号もそろえた。
  [LuaLaTeX の比較手順](yumark-amsmath.md)で生成したログと、`LM_MATH`、`STIX_MATH`、
  `YUMARK_LIST_FONT` に指定した各フォントを使った。分数、二項係数、括弧など
  50 例の幅・高さ・深さの最大絶対差は 0.00752 pt。字形全体の一致を示す検査ではない。
- [紙面の検査](../../apps/yumark-app/web/check/paper.rs)では、記事、数式パネル、三角形の
  3 原稿をそれぞれ 4 種類の値で組んだ。ボタン版は幅 960、375、320 px、スライダー版は
  幅 320 px で、選択後の画素を通常の `math_pdf --html` と照合した。操作欄は画像の照合中に隠した。
  スクリプトを切った初期画面と、印刷用メディアでの選択値も照合した。
- スクリプトを切ったボタン版とスライダーを操作した後の紙面で、分数の左端から右端まで
  ポインターを動かし、選択結果が横一列にした式と一致することを検査した。
- [アプリの検査](../../apps/yumark-app/web/check.rs)では事前計算した画面、
  分割した Wasm、単一ファイルの Wasm を開いた。入力と選択範囲、変換中の入力、
  計算用ファイルの読み込みに失敗した後の再試行も扱う。

## 出力サイズ

[手順](../../apps/yumark-app/web/README.md)の候補を渡し、`--strip-source` を付けずに生成した。
表の数値はファイルのバイト数。HTTP の転送時間は測っていない。

| ファイル | HTML | 最初の操作で読む共通部分 | 最初の操作で読む固有部分 |
| --- | ---: | ---: | ---: |
| article.html | 56,228 | 0 | 0 |
| panel.html | 35,830 | 0 | 0 |
| area.html | 51,769 | 0 | 0 |
| dimensions.html（159 候補） | 43,563 | 0 | 0 |
| variance.html | 8,419 | 0 | 0 |
| latency.html | 14,407 | 4,093,620 | 1,130,303 |
| book.html | 14,296 | 4,093,620 | 1,158,731 |
| studio.html | 5,226,350 | 0 | 0 |

`book.html` と `latency.html` は計算用ファイルを一つ共有する。
`studio.html` は操作前に Wasm を含む HTML 全体を読み込む。

## 描画とコピー

[組版](../../crates/yu-core/examples/math_pdf/html.rs)では、見える字形を SVG で、
読み上げ用の木を MathML で出力する。
[選択用のテキスト](../../crates/yu-core/examples/math_pdf/html/selection.rs)も
HTML に含める。SVG の実寸と書記素の数から透明な文字の間隔を計算する。
式全体を選ぶと `n/(n+1)` のような文字列を得る。式中の選択位置は近似であり、
分母のみを二次元の領域として選んだり、原稿の綴りを復元したりする機能はない。

研究サイトの試作では、ページ内で共有する字形を最初の参照の直前に配置した。
日本語の距離空間の解説をループバックで配信し、先頭の 15 個の式を送ったところで
本文の残りの送信を保留した。Chromium でスクリプトを切り、受信途中に画面を取得し、
`document.readyState` が `loading` の間に 15 個すべての SVG の描画幅が正になった。
字形を末尾に集めていた版では 0 個だった。これは受信順序の検査で、通信速度の比較ではない。

Firefox 162.0.2 では非表示の MathML の最小幅が行に影響しないことを調べた。
WebKitGTK 2.52.6 ではクリップした高さ 0 の選択欄は反転表示されてもコピーすると空になるため、
高さを 1 px にして負の余白で相殺した。試作用のローカルページを両者でドラッグし、
日本語の本文と二つの式を続けて選べた。WebKitGTK では Xvfb 内のクリップボードとも照合した。
この追加検査は上の Cargo の検査には含まれない。iOS と macOS の実機は検査していない。

## 核との関係

言語の構文と核の評価規則は変えていない。紙面の各候補は通常のファイル読み出しと
原稿の実行で求め、字形の共有、画面の組み立て、選択はホスト側が扱う。
[ScreenPublication.replay](../../lean/Yulang/ScreenPublication.lean) は
各ボタンでの対応を仮定して有限列の実行を扱う。ここでの HTML 出力、ブラウザでの選択、
Wasm の実装がこの仮定を満たすという主張は含まない。
