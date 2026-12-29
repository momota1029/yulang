# Yumark の紙面を手元で再計算する

2026-12-26 に `6b0807ee7a` から分けた版で実施。対象は `286d54c536` の
`yulang paper`。以前の[紙面とアプリの配布](2026-12-26-yumark-publish.md)に、
数値や UTF-8 テキストを書き換えられる紙面を加えた。
[発行手順と制限](../../apps/yumark-app/web/README.md)にコマンドを掲載している。

## 例と配布量

同じ原稿を初期値で PDF に組み、HTML には操作に応じて変わる箇所を加えた。
表の単位はバイト。通常版はファイルから直接開ける。掲載版は `--external-js` を指定し、
同じオリジンの HTTP で配信した。HTTP の圧縮やキャッシュを適用する前の長さを示す。

| 原稿 | 指定 | 通常版の HTML | 掲載版の HTML | 掲載版の操作用 JS |
| --- | --- | ---: | ---: | ---: |
| [球面の四乗の平均](../../apps/yumark-app/web/paper/fourth.yu) | 次元 1〜60、初期値 9 | 78,039 | 58,252 | 19,841 |
| [フィボナッチ数](../../apps/yumark-app/web/paper/cassini.yu) | 第 35〜45 項、初期値 40 | 68,404 | 60,481 | 7,977 |
| [再計算の仕組み](../../apps/yumark-app/web/paper/mechanism.yu) | 6 場面 | 44,211 | 43,631 | 634 |
| [単位円](../../apps/yumark-app/web/paper/circle.yu) | 分子と分母、初期値 1 と 2、追加 5 組 | 52,834 | 35,423 | 17,465 |
| [応答時間](../../apps/yumark-app/web/paper/response.yu) | 下限とログ、初期値 41、追加 42 と 50 | 39,960 | 24,169 | 15,845 |

すべて `--strip-source` を指定した。球面とフィボナッチ数は `--slider`、
下の 2 本は `--input` と `--preset` を指定した。
前者と 6 場面の解説は事前計算だけで動く。
単位円の追加の組は順に `2,2`、`2,1`、`2,3`、`1,3`、`1,1`。

自由入力を初めて計算するときは、通常版で共通コード 3,909,611 と原稿別の状態
（単位円 7,674,420、応答時間 7,665,996）を別途読む。掲載版では共通コードが
3,905,758、Worker の JS が 3,798。状態は同じ。掲載版を単位円、応答時間の順で開き、
後者で共通の 2 ファイルが再利用されることを確認した。`--standalone` で
それぞれを一枚にまとめた場合は、最初から HTML が 11,636,017 と 11,614,719 になる。
この比較からネットワークを含む表示時間は推定できない。

## どこまで再計算するか

[発行処理](../../apps/yumark-app/src/publish/paper/input.rs)は、端末で組んだ最初の
紙面と発行時に Wasm で組んだ紙面を照合する。
[数式の描画](../../crates/yu-core/examples/math_pdf/html/svg/paper.rs)には紙面内で共有できる
字形を収録する。文中の式には段落の字下げを重ねない。
[行分割](../../crates/yu-core/examples/math_pdf/html/spacing.rs)では式に接する和文の
開き括弧、閉じ括弧、句読点を同じ行に残す。文字の選択用の列も MathML も残す。

[入力処理](../../apps/yumark-app/web/paper/input.js)は次の三つを区別する。

- 事前計算を使えるかどうかは全入力で決める。元のログで下限 42 なら 3 件中 1 件、合計 72 ms。
  68 ms の行を加えた後に同じ 42 に戻すと 4 件中 2 件、合計 140 ms になる。
- 送信の基準は、同じ Worker に最後に渡した入力である。エラーが出た入力も含み、
  事前計算で答えた分は含めない。変更のない欄には `null` を置く。
  [紙面の実行](../../crates/yu-core/examples/math_pdf/html/reader/session.rs)は
  入力を復元して検査済みの原稿を再実行する。下限だけを変えた場合もログは再集計する。
  式の描画は前回と一致する箇所を再利用する。
- 表示の差分は最初の紙面が基準になる。古い応答を飛ばしても、前の変更を取り消せる。
  入力欄と内容が同じ表示要素はそのまま使う。計算失敗時は最後に成功した紙面を残す。

Worker に直接、`GET /api/v2/x-7 took 71 ms\r\n` を 8,192 回と
末尾の `GET /api/q took 12 ms` を渡した。下限 50 で 8,193 件中 8,192 件、
71 で合計 581,632 ms、72 で 0 件。入力配列の JSON を UTF-8 にすると
ログを含む回は 245,792 バイト、以降の `["71\n",null]`、`["72\n",null]` は
各 13 バイトだった。これはブラウザのメッセージ実装の転送量ではない。
Wasm の線形メモリは復元直後 76,546,048 バイト、最初の変更後 78,839,808 バイト。
大きいログとその後の 64 操作の末尾でも同じ長さだった。
JS のヒープやプロセス全体の上限はこの検査からは分からない。

原稿、コメント、初期入力は公開物に含まれ得る。`--strip-source` が除くのは位置情報である。
初期表示で全入力を読み、段落と式の配置、字形の範囲を保つ原稿が対象となる。

## 検査

Rust 1.100.1、Linux x86-64。組版用のフォントと参照ログを
[既存の配布検査](2026-12-26-yumark-publish.md)に合わせた。
Wasm は別のビルド先で `cargo yumark-web` と `cargo yumark-paper` を実行した。
`YUMARK_WEB_RUNTIME` と `YUMARK_PAPER_RUNTIME` にそれぞれを指定してビルドし、
`MATH_PDF` にはその組版器の検査用コピーを指定した。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo check --locked --target wasm32-unknown-unknown -p yu-core \
  --features syntax,pdf,preview-cache,yu-syntax/playground-stack \
  --example yumark_preview --example yumark_paper
cargo build --release --locked -p yu-core -p yumark-app -p yulang-lsp \
  --features yu-core/syntax,yu-core/pdf --bin yulang --bin yulang-lsp --bin yumark-app --example math_pdf
cargo test --release --locked -p yumark-app --features yu-core/pdf -- --test-threads=1
cargo test --release --locked -p yumark-app --features yu-core/pdf \
  --test yumark_web -- --ignored --test-threads=1
cargo test --release --locked -p yu-core -p yumark-app --features yu-core/syntax,yu-core/pdf \
  --example math_pdf -- --include-ignored --nocapture --test-threads=1
```

- アプリ 57 件、ブラウザ 11 件、組版 160 件が成功した。
  [入力の検査](../../apps/yumark-app/web/check/input.rs)にはファイルの読み込み、IME、
  拒否した入力からの回復、読み込み失敗後の再試行、古い応答の破棄を含む。
  [数値例の検査](../../apps/yumark-app/web/check/numbers.js)では 71 箇所を
  JS の整数、BigInt、Number で別に計算し、選択用の文字列と照合した。
- 配布した HTML を Chromium、Firefox、WebKitGTK と Windows の Edge で開いた。
  球面の 57 次元で `1/10` を選べた。段落幅を 275〜503 CSS px まで 3 px 刻みで変え、
  対象の句読点が式から離れないことを確認した。Chromium では単位円とログの変更後を、
  同じ値で組んだ静的 HTML と 320、375、960 px で比べ、6 組の画像が一致した。
  数式や図を含む各 PDF はフォント埋め込み付きの A4 一枚だった。
- Linux の GNU 版と musl 版はネットワーク、開発ツール、システムフォントのない環境で
  フォント同梱版から生成した。Windows x86-64 では MSVC 用の配布物を日本語と空白を
  含む場所に展開した。5 本の通常版 HTML と 3 ファイルの JS が Linux 版と一致した。
  PDF はテキストを抽出して比較した。macOS と実機のモバイルブラウザは未検査。
- `lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と
  [Lean CI](../../.github/workflows/lean.yml)の実行例 24 件を検査した。
  公理監査は Yulang 148,851 宣言、SpecExamples 41 宣言で通過した。

[ScreenPublication.Paper](../../lean/Yulang/ScreenPublication.lean) は固定個数の
入力と表示位置を扱う。送信側と Worker の直前の入力が一致する前提で
`dispatch_exact` が全入力の復元を示す。`withPresets_exact` は事前計算が
命中したすべての入力で再計算と一致することを仮定し、有限列での結果を比較する。
`install_exact` と `receive_exact` は差分の入れ替えと応答番号、失敗時の表示を扱う。
前二つの公理は `propext` と `Quot.sound`、後二つは加えて `Classical.choice` だった。
符号化、応答番号の一意性、原子的な入れ替え、Rust・Wasm・JS の実装とこのモデルの対応は
この証明の対象外である。
