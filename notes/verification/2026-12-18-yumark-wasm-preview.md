# ブラウザ内で和文論文を編集して組版する

以下は初版の記録。保存と復元、長い原稿、圧縮後の容量は
[長い原稿の Wasm プレビューと下書き保存](2026-12-18-yumark-live.md)を参照。

2026-12-18。基準は `89cbe5b6fb`。[組版の設計](../design/yumark-typesetting.md#wasm-で編集と組版を行う試作2026-12-18)と
[三章の和文論文](../../examples/yumark_article/main.yu)を参照。対象は五ファイル、計 6,951 バイト。
親原稿、序論、方法、結論、計算用モジュールを一つずつ切り替えて編集できる。

## 手元で開く

Rust の `wasm32-unknown-unknown`、`wasm-bindgen` 0.2.130、Node.js、
TeX Live の `kpsewhich` と下記三書体が必要。ルートから実行する。

```sh
rustup target add wasm32-unknown-unknown
cargo install wasm-bindgen-cli --bin wasm-bindgen --version '=0.2.130' --locked
sh web/playground/scripts/build-preview.sh
```

`${CARGO_TARGET_DIR:-target}/yumark-preview.html` を Chromium で直接開く。
同じ場所の `yumark-preview/` 以下はループバックで静的配信する場合に使う。
生成した HTML は 30,208,232 バイト。書体と原稿の全コードを含むローカル検査用のファイルである。
生成物は Git や Pages に含めない。Wasm 単体は 10,597,219 バイト。

「方法」タブで `$$1^2+2^2+2^2=9$$` の最初の指数を変える。元に戻すと元の紙面が現れる。
紙面をクリックすると対応する章の原稿を選択する。実行を停止すると Worker を破棄する。
次回は書体と処理系を読み直す。編集はタブ内に限り、再読み込みで失われる。
現版は見本の五ファイルと書体、数式記号集合を使う。任意のフォルダーの読み書きは扱わない。

## 検査

```sh
cargo fmt --all --check
cargo xtask check-graph
cargo check --workspace --locked
cargo test --locked -p yu-core --features syntax,pdf --lib -- 'typeset::' 'syntax::script::document::' --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_modules --test yumark_chapters --test typeset --test pagination --example math_pdf -- --test-threads=2
cargo build --locked --release -p yu-core --features syntax,pdf --example math_pdf
t=$(realpath "${CARGO_TARGET_DIR:-target}")
bin="$t/release/examples/math_pdf"
python3 -B tools/census/yumark_article_chapters.py "$bin"
(cd "$t/yumark-preview" && "$bin" --map --flow main.yu ../paper.pdf \
  '𝑎𝑏𝑐𝑑𝑒𝑓𝑔ℎ𝑖𝑗𝑘𝑙𝑚𝑛𝑜𝑝𝑞𝑟𝑠𝑡𝑢𝑣𝑤𝑥𝑦𝑧+−=0123456789√()×,⋅≤≥→∑∫C' \
  STIXTwoMath-Regular.otf HaranoAjiMincho-Regular.otf --body HaranoAjiGothic-Medium.otf > ../paper.map)
npm ci --prefix web/playground
CHROMIUM="$(command -v chromium)" YUMARK_MAP="$t/paper.map" \
  node web/playground/scripts/check-preview.mjs "file://$t/yumark-preview.html" --measure
```

- Rust の対象テスト 18 + 89 件、整形、依存グラフ、ワークスペース検査に成功した。
  論文の HTML、PDF、目次幅の再計算も既存の検査に通った。
  出力先を分ける前後でネイティブの PDF と位置表はそれぞれバイト単位で一致した。
- [ブラウザ検査](../../web/playground/scripts/check-preview.mjs)では最初から通信を切り、
  二ページの位置表 1,468 件がネイティブと一致した。数式一文字の変更と節の挿入で、毎回組み直した結果と
  差分実行の描画命令、位置表が一致した。数式変更ではコードと 37 段落を再利用した。
  未定義名への編集と復帰、古い応答の破棄、クリックでの原文選択、拡大と幅合わせも検査した。
  PDF と画面を異なる描画器でラスタライズした結果の画素比較は行っていない。

## 数式を一文字変えて表示するまで

Linux、Core i7-12700、rustc 1.100.1、release Wasm、Node.js 26.14.0、
Chromium 159.0.8154.58、ヘッドレス、1,360 × 940。各版で `method.yu` の同じ
`1^2+` を `1^3+` に変え、各回の後に元へ戻す。Playwright の `fill` で章のテキスト欄を更新した。
一括側ではコンパイル結果と段落キャッシュを捨てる。どちらも読み込み済みの同じ Worker と書体、
字形の輪郭、Canvas を使う。初回ダウンロードと Wasm の起動時間は含めない。
一組の予熱後、先後を交替して三組測った。単位は ms、中央値（最小–最大）。

| 工程 | 一括 | 差分 |
| --- | ---: | ---: |
| 原稿の受け取りとコンパイル | 250.4（227.9–320.4） | 4.6（4.2–5.2） |
| 引数準備と VM 実行 | 25.5（22.1–26.0） | 25.1（23.5–36.5） |
| 参照解決、組版、描画命令と位置表の構築 | 5.2（5.1–6.5） | 0.7（0.6–0.9） |
| 入力イベントから表示の機会まで | 337.7（302.2–400.0） | 71.8（63.1–72.3） |

最後の行は入力イベントから Canvas への描画後二回目の `requestAnimationFrame` まで。
Worker との往復、JSON 変換とブラウザのフレーム待ちを含み、実ディスプレイへの提示時刻は測っていない。
組版は段落の行分割を再利用しても全体の改ページ、参照、位置を決め直す。
ファイル集合の受け渡し、位置表と描画命令の転送、変更がないページの比較も原稿量に応じて増える。

比較は計三起動、実時間合計約 49 秒。各起動とも同じ予熱と三組。最初の二起動はループバック版で、
16 ms 待つ版が 368.2（337.3–374.8）対 86.8（71.7–90.7）、
同じタスクの入力をまとめ次のタスクで送る版が 351.4（306.1–468.4）対 73.3（62.7–144.2）。
待ち時間の変更だけの効果は切り分けられない。表は三起動目の単一 HTML 版である。
長い原稿、実際の日本語入力中の遅延分布、別のブラウザや端末は未測定。
