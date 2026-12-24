# Yumark の紙面とアプリを HTML で配る

[球面の次元と分散](paper/main.yu)は、次元を選ぶと本文中の分数が変わる。
[三角形の面積](paper/area.yu)では、底辺の分割数に合わせて階段の図、図の説明、面積の上下界が変わる。
どちらも同じ原稿から通常の HTML と PDF を作れる。配布用の HTML は単独で開ける。
JavaScript を切っても初期値の紙面が読める。

| 原稿と目的 | ビルド | ブラウザで行う処理 |
| --- | --- | --- |
| 組版済みの紙面で図や式を動かす | `yumark-app paper` | 事前に組んだ部分を差し替える |
| ボタンで操作する小さなアプリ | `yumark-app web --precompute` | 事前に計算した画面に切り替える |
| 自由入力を処理するアプリ | `yumark-app web` | 最初の編集かクリックで Wasm を読み込む |

## 同じ原稿から紙面を作る

Rust を用意し、リポジトリのルートで実行する。HTML の作成と組版は Rust で行う。
`math_pdf` は[組版用のフォント](../../../README.md#typeset-a-yumark-manuscript)を使う。
フォント同梱版を展開した場合は、その中の `share/yulang/fonts` を
`YUMARK_FONTS` に指定できる。この手順で Wasm は使わない。

```sh
app=apps/yumark-app
paper="$app/web/paper"
out=target/yumark-web
mkdir -p "$out"
cargo build --locked --release -p yu-core -p yumark-app --features yu-core/syntax,yu-core/pdf \
    --example math_pdf --bin yumark-app

target/release/yumark-app paper "$paper/main.yu" "$out/article.html" \
    "n = 2" "n = 10" "n = 100" "n = 1000"
target/release/yumark-app paper "$paper/panel.yu" "$out/panel.html" \
    "n = 2" "n = 10" "n = 100" "n = 1000"
target/release/yumark-app paper "$paper/area.yu" "$out/area.html" \
    "n = 2" "n = 4" "n = 8" "n = 16"

target/release/examples/math_pdf --flow "$paper/main.yu" "$out/article.pdf"
```

別の場所にビルドした場合は `MATH_PDF` に実行ファイルのパスを指定する。
[式だけの原稿](paper/panel.yu)は[記事](paper/main.yu)と[同じ式](paper/results.yu)を埋め込む。
既存のページには例えば次のように置ける。高さは原稿の内容とボタンの折り返しに合わせる。

```html
<iframe title="球面の次元と分散" src="panel.html"
        style="display:block;width:100%;height:24rem;border:0"></iframe>
```

### 選択肢を増やす

ボタン版は最初の候補を初期値にする。候補が多いときは `--slider` に初期値の文字列を渡す。
次の Bash の例は 2 から 160 までを順に並べ、最初に 24 を表示する。

```bash
target/release/yumark-app paper --slider "n = 24" "$paper/panel.yu" "$out/dimensions.html" "n = "{2..160}
```

スライダーの位置は候補の順番に対応する。数値の間を補間する処理はない。
変わる部分の HTML をまとめて gzip 圧縮し、最初の入力時にブラウザ内で展開する。
操作には `DecompressionStream("gzip")` を使う。印刷時には選択中の紙面だけが残る。
ボタン版の候補は HTML の `template` に入る。候補を渡さないと操作用のスクリプトは入らない。

### 原稿から値を受け取る

- ビルダーは候補ごとに空の作業ディレクトリを用意する。候補を改行なしの UTF-8 で
  `yumark-choice.txt` に書き、通常の `math_pdf --html` を 1 回ずつ実行する。
  [値を読むコード](paper/values.yu)は `~"n = :digits"` と `to_int` で正の整数を取り出す。
  ファイルがない通常の組版では見本の初期値を 2 とする。
  このファイルの扱いは見本とビルダーの取り決めである。
- 入力に応じて、数式、同じ寸法のインライン SVG 図、単純な文字列の内容を変えられる。
  段落構造、式の数、原稿中の位置や外側の書式は固定する。
  変化する箇所の直前のブロックに一組の操作欄を置く。
  外部画像を参照する原稿では画像も同じ相対位置に配る。
- [出力処理](../src/publish/paper.rs)は `math_pdf` 固有の HTML を読む。
  同じ輪郭の字形を共有し、配置、基線、和欧文の間隔と読み上げ用 MathML を残す。
  SVG に最初から字形を置き、同じ式に透明な選択用テキストを重ねる。分数は `1/(n+1)` のように横一列でコピーできる。
  数式の SVG、選択用テキスト、MathML は一緒に交換する。`--strip-source` は生成物から原稿位置の属性を取り除く。
  書体が足りず有効な式を SVG にできない場合や、
  候補間で文書の構造が変わった場合は、出力を更新せずエラーにする。
- 信頼できる公開用の原稿を使う。`math_pdf` はビルド環境で各候補の原稿を実行する。
  作業ディレクトリの分離は権限の制限を意味しない。候補が増えると組版回数とビルド時の
  メモリ使用量も増える。配布した候補はすべて読者から参照できる。

## ボタンで操作するアプリ

[アプリの画面](../README.md)の定義と操作は一つの `.yu` ファイルに書く。
[球面の例](../examples/variance.yu)では、［n = 100］を押すと拡大後の分散が `100/101` になる。
この例にはフォントや Wasm 向けのツールは不要である。

```sh
app=apps/yumark-app
out=target/yumark-web
mkdir -p "$out"
cargo build --release --locked -p yumark-app --bin yumark-app
target/release/yumark-app web --precompute "$app/examples/variance.yu" "$out/variance.html"
```

`--precompute` は初期状態から到達できる全画面で、すべてのボタンを通常のクリックと同じ経路で検査する。
戻り先を決めるときは、見た目が同じでも内部状態が違えば別のページとして扱う。
結果は `cargo run --locked -p yumark-app -- precompute "$app/examples/variance.yu"` でも調べられる。
配列の先頭が初期ページで、各ページの `next` はボタン ID を 0 始まりのページ番号に対応させる。

この出力方式では、編集可能な入力欄、実行に失敗するボタン、64 ページまたは合計 512 遷移を超える展開を検出すると、
途中までの表を配らずビルドを中止する。表はプロセス内で直接 HTML に変換する。
これらの制限は小さな例を事前計算するために設けたもので、Yulang の言語規則には含まれない。

## 自由入力を受けて再計算する

[ログ集計](../examples/latency.yu)は `~"…"` で GET の行を読み取り、指定した下限以上の時間を合計する。
[本](../examples/book.yu)では原稿を入力して章を追加できる。どちらも入力が決まってから計算する。
最初のクリックか編集時にだけ、ブラウザが計算用のファイルを読み込む。Inbox の切り替えには不要である。

次の準備はビルド環境で一度行う。Wizer 11.0.3 を単独で用意し、環境変数 `WIZER` に
実行ファイルの場所を指定する。`PATH` に `wizer` があれば指定を省ける。

```sh
rustup target add wasm32-unknown-unknown
cargo install wasm-bindgen-cli --bin wasm-bindgen --version '=0.2.130' --locked
export WIZER=/path/to/wizer
cargo build --release --locked -p yumark-app --bin yumark-app
```

```sh
app=apps/yumark-app
out=target/yumark-web
mkdir -p "$out"
target/release/yumark-app web "$app/examples/latency.yu" "$out/latency.html"
target/release/yumark-app web "$app/examples/book.yu" "$out/book.html"
target/release/yumark-app web --standalone "$app/examples/studio.yu" "$out/studio.html"
```

| 出力方式 | 配布するもの | ブラウザでの計算 |
| --- | --- | --- |
| `--precompute` | HTML 1 枚 | 事前計算した画面を切り替える |
| オプションなし | HTML と隣の `yumark-code-*.js`、`yumark-app-*.js` | 最初の操作で 2 ファイルを取得し、Worker 内の Wasm で実行する |
| `--standalone` | Wasm も含む HTML 1 枚 | 最初の操作で Worker を起動する。ファイル全体は最初から転送する |

オプションなしで公開するときは、出力先のディレクトリをまとめて静的サーバーに置く。
計算用のファイル名は内容で決まる。同じビルドの実行コードを同じ場所に置けば、ブラウザの HTTP キャッシュを再利用できる。
先に計算用のファイルを置き、次に HTML を更新する。古い HTML を開いている人が後で操作する場合には、
その版のファイルも必要になる。ビルダーは古い出力を削除しない。

## 動作と制約

- `yumark-app web` が扱うのは `yumark-app` の画面と操作を定義した単一ファイルである。
  原稿に `show_app` と `my tools()` を書く。通常の CLI スクリプトや組版用の原稿はそれぞれの出力先を使う。
- 信頼できる公開用のソースから作る。Wizer は線形メモリを保存する。
  コメント、初期状態、埋め込んだデータを含め、ソース全体が配布先から読めるものとして扱う。
  事前計算したページも、まだ表示していない結果を含む。
- Wasm 版では、ビルド時に型検査と初期実行を済ませる。操作ごとに同じ検査済みプログラムを実行し、
  前後の画面の差分だけを DOM に反映する。アプリの内部計算には毎回実行する部分がある。
  入力は変換の確定を待ち、最後の入力から 100 ミリ秒後に送る。操作に失敗すると確定済みの画面を保つ。
- 入力はブラウザ内で処理し、再読み込みすると初期状態に戻る。アプリは `Host::Preview` で動き、
  ファイル、時計、ネットワークには直接アクセスできない。公開用サーバーは静的ファイルを配信する。
- JavaScript を無効にしても最初の画面を読める。Wasm 版の操作には Web Worker、
  WebAssembly、`DecompressionStream("gzip")` などを使う。スクリプトや `blob:` Worker、
  `data:` モジュールを制限するサイトでは、配布先の設定との適合を確認する。

## ブラウザで検査する

検査は一時ディレクトリに試料を生成し、Chromium の DevTools Protocol 経由で操作する。
紙面には上の `math_pdf` と組版用フォント、アプリには Wasm のビルド環境が必要である。

```sh
export CHROMIUM=/path/to/chromium
cargo test --locked --release -p yumark-app --test yumark_web -- --ignored --test-threads=1
```

[紙面の検査](check/paper.rs)は各候補で通常の HTML を生成し、操作欄だけを隠して
画面全体の画像を比較する。図や分数の値、JavaScript 無効時、印刷用の表示も検査する。
[アプリの検査](check.rs)は JavaScript 無効時の初期表示、オフラインでの操作、IME の確定、
入力エラーからの復帰を調べる。さらに一時的なループバック接続で遅延読込、入力の競合、
共通ファイルの再利用、取得失敗時の再試行を検査する。
