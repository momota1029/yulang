# 受け手を省略したラムダと色分けの検査

## 構文

基点は `21786e3d70810bd1edc029b71cfb5cacea60b6a8`、比較対象はこの基点に `963335280c` と同じ差分を適用した版。
[受理条件と核への展開](../design/2027-01-01-receiver-lambda.md)に従う。

```sh
cargo test --locked --offline -p yu-syntax --lib unary_lambda
cargo test --locked --offline -p yu-syntax -- --test-threads=3
```

ラムダ関連の33件は成功した。ライブラリー全体は成功1,769件、失敗1件、無視2件。
失敗したのは `recovery_mutation_tests::valid_corpus_cst_matches_phase_1_fingerprints`。
基点を別の作業ツリーに展開して次のコマンドで比較した。

```sh
cargo test --offline --locked --config 'profile.dev.package.yu-syntax.opt-level=0' -p yu-syntax --lib valid_corpus_cst_matches_phase_1_fingerprints
```

両版で実測289件、期待288件。テストが出力した左右の配列をそれぞれ重複を含めて比較し、一致を確認した。
次の表は実測と期待の片方だけに現れた行である。期待ファイルは変更していない。

| 区分 | 入力 | ソース | CST |
| --- | --- | --- | --- |
| 実測のみ | `spec/02-declarations.md` | `4fcc32ea2490ffc0` | `ca47a40cd5fbe86f` |
| 実測のみ | `spec/yumark.md` | `2d2184a0d3ade716` | `d40db8b0dac7d141` |
| 実測のみ | `spec/yumark.md` | `316f8b43d4e32c17` | `3a9168991d25ff32` |
| 期待のみ | `spec/yumark.md` | `060282440cde7def` | `860028f669cbfc77` |
| 期待のみ | `spec/yumark.md` | `33bf5cffd0d5ba3f` | `573b0df392e18d72` |

## 実行とエディター

上の基点に `963335280c` と `8ec59e0dfb` の変更を載せた作業ツリーで次を実行した。

```sh
cargo test --offline --locked -p yu-core --features syntax,cps-experiment \
  --test script_methods --test editor --test editor_members --test editor_colors
cargo test --offline --locked -p yulang-lsp -p yu-playground
```

計96件が成功した。省略形では外側の引数の参照、入れ子、引数なしの呼び出し、添字を確認した。
色分けでは関数を格納したフィールド、括弧のないメソッド、型変数、操作、パターン、
文字列の埋め込み、Yumark 内の例のスコープと UTF-16 の位置を検査した。
端末では `yuami repl` の疑似端末に `[1,2].map(\.add(1))` を入力した。
結果は `[2, 3]` で、`NO_COLOR=1` とパイプ入力では色指定を出力しなかった。

## ブラウザ

```sh
cd web/playground
npm ci --offline --ignore-scripts
npm run build:yumark
npm run build:wasm
node_modules/.bin/tsc --noEmit
node_modules/.bin/vite build
node scripts/check.mjs
node scripts/browser.mjs
npm run check:projects
node scripts/check-modes.mjs
```

Node 26.14.0、wasm-bindgen 0.2.130、Chromium 159.0.8154.58 を使った。
`CHROMIUM` に実行ファイルを指定した。WebAssembly の例11件、ブラウザの例29件、REPL とプロジェクトの検査は成功した。
ライトとダークの両方で `xs.map(\.unbox).map(\.show)` のメソッドと `\.value` のフィールドの表示を目視した。
公開用の組版プレビューは開発中にビルドを開始した版を使った。

`check-modes.mjs` の色の一致、入力位置、補完までを確認した。
補完は [§2.4](../../spec/02-declarations.md) の一括取り込みに従う。
記事の `std::mark::typeset::*` は `c5a7f71c4b` から `proof_period` を含むため、検査も候補3件の順序と挿入結果を確認する。
その後の159行目で、英語見本が期待2ページに対して3ページとなった。
[12月30日の検査記録](2026-12-30-first-edit.md)にも同じ不一致がある。ページ数の期待値は維持し、これ以降の検査は未確認。

## VS Code 拡張

次の手順で開発用の組版エンジンと書体を用意した。Node のテストは17件成功、4件スキップ。
配布用の追加書体、保存済みの対応表、インストール済みの変換処理、TeX プレビューの検査は実行していない。

```sh
cargo build --locked --offline -p yu-core --features syntax,pdf --example yumark_canvas
node web/playground/scripts/yumark-fonts.mjs apps/vscode/dist/fonts
ln -s "$CARGO_TARGET_DIR/debug/examples/yumark_canvas" apps/vscode/dist/yumark_canvas
npm --prefix apps/vscode test --offline
```

## 取り込み前の確認

`6874a4cb6b` に載せ直し、`git range-diff` で3件のパッチが同一であることを確認した。
WebAssembly とブラウザの結果は載せ直し前のもの。載せ直し後に次を実行した。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo test --locked -p yu-core -p yulang-lsp --features yu-core/syntax \
  --test editor --test editor_colors --test editor_members --test script_methods \
  --bin yuami-lsp -- --test-threads=3
cargo test --locked -p yu-syntax --lib unary_lambda
```

整形、依存関係、ワークスペースの検査と、エディター、メソッド、言語サーバーの57件が成功した。
構文のラムダ関連33件も成功した。Lean のビルド、公理監査と Rust 全体のテストは実行していない。
