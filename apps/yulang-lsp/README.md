# Yulang 言語サーバー

リポジトリ直下で `cargo build --locked -p yulang-lsp` を実行する。
エディターの LSP クライアントに `target/debug/yulang-lsp` の絶対パスを指定し、
`.yu` のファイルに割り当てる。引数は不要。標準入出力の JSON-RPC を使う。

- 開いたファイルの全文と差分を UTF-16 の位置で受け、版ごとに解析する。
  通常のコンパイルと共通の構文木、名前解決と型推論を使う。原稿を実行しない。
- `publishDiagnostics` でコンパイラが返す最初のエラーを知らせる。
  保存済みの子の診断はその子の位置に表示し、親を再解析したときに更新する。
- `definition` で定義へ移動する。別の章のラベルも対象になる。
  `hover` は推論した型や明示された型を表示し、型を取得できないときは名前の種類を表示する。
- `completion` は現在のファイルでその位置から見える宣言の前方一致。
  `semanticTokens/full` は宣言、引数、関数、型、名前空間、ラベルなどを区別する。

現在の単体解析は file URI ごとに一つの原稿を入口とし、依存先はディスクから読む。
入力途中には構文木から得られた情報だけを表示できる場合がある。
ワークスペース全体の索引、リネーム、外部文献の内容検査は含まない。

```sh
cargo test --locked -p yulang-lsp
cargo build --locked -p yulang-lsp
python3 -B tools/census/yulang_lsp.py target/debug/yulang-lsp
```

最後の検査は実プロセスを起動し、和文・補助平面の文字・CRLF を含む文の部分編集、
型エラーと回復、古い版の無視、子の修正、実原稿の式への移動、終了までを再現する。
