# Yulang 言語サーバー

リポジトリ直下で `cargo build --locked -p yulang-lsp` を実行する。
エディターの LSP クライアントに `target/debug/yulang-lsp` の絶対パスを指定し、
`.yu` のファイルに割り当てる。引数は不要。標準入出力の JSON-RPC を使う。

- 開いたファイルの全文と差分を UTF-16 の位置で受け、版ごとに解析する。
  通常のコンパイルと共通の構文木、名前解決と型推論を使う。原稿を実行しない。
- `publishDiagnostics` で構文エラーを検出したファイルの診断を原文順に知らせる。
  閉じ括弧が二つ足りない場合は同じ位置に二件表示する。名前や型のエラーは先頭の一件を返す。
  保存済みの子の診断はその子の位置に表示する。子の保存時は、開いている原稿のうち
  その子を読み込んだものも再解析する。
- `definition` で定義へ移動する。別の章のラベルも対象になる。
  未保存の子の中で移動先の位置を保証できないときはジャンプを保留する。
  `hover` は推論した型や明示された型を表示し、型を取得できないときは名前の種類を表示する。
- `completion` は現在のファイルでその位置から見える宣言の前方一致。
  `child::` や `\method::w` の位置では、そのモジュールの公開する値と参照名から選ぶ。
  再公開の別名を含め、非公開の名前や複数の宣言を指す曖昧な名前は候補から除く。
  Yumark の `\名前` と `[本文]:名前` では、原稿で開いた標準モジュールの値や別名も候補になる。
  例えば `\conte(` の名前の末尾から `contents` を選ぶと `\contents(` に変わる。
  閉じ括弧が欠けている診断は `)` を入力するまで残る。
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

## Neovim 0.11 の例

`server` はビルドした実行ファイルの絶対パスに書き換える。次の設定では
`.yu` を開くとサーバーに接続する。挿入モードで Ctrl+Space を押し、
Ctrl+N と Ctrl+Y で補完候補を選んで確定する。通常モードの K で型を表示し、
F12 で定義へ移動する。

```lua
local server = "/path/to/yulang/target/debug/yulang-lsp"
vim.api.nvim_create_autocmd({"BufRead", "BufNewFile"}, {
  pattern = "*.yu",
  callback = function(ev)
    vim.bo[ev.buf].filetype = "yulang"
    local id = vim.lsp.start({name = "yulang-lsp", cmd = {server}, root_dir = vim.fn.getcwd()})
    if not id then return end
    vim.bo[ev.buf].completeopt = "menuone,noselect"
    vim.lsp.completion.enable(true, id, ev.buf)
    local opts = {buffer = ev.buf}
    vim.keymap.set("i", "<C-Space>", vim.lsp.completion.get, opts)
    vim.keymap.set("n", "K", vim.lsp.buf.hover, opts)
    vim.keymap.set("n", "<F12>", vim.lsp.buf.definition, opts)
  end,
})
```

Neovim と Python の pynvim があれば、個人の設定やプラグインを読み込まずに再現できる。
検査は一時ディレクトリの複製で行う。

```sh
python3 -B tools/census/yulang_nvim.py "${CARGO_TARGET_DIR:-target}/debug/yulang-lsp"
```
