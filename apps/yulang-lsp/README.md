# Yulang 言語サーバー

リポジトリ直下で `cargo build --locked --release -p yulang-lsp` を実行する。
エディターの LSP クライアントに `target/release/yulang-lsp` の絶対パスを指定し、
`.yu` のファイルに割り当てる。引数は不要。標準入出力の JSON-RPC を使う。

通常の CLI と検査結果を共有する場合は、同じビルドの実行ファイルを使う。
配布アーカイブには両方が入っている。ソースから両方を用意する場合は次のようにする。

```sh
cargo build --release --locked -p yu-core -p yulang-lsp --features yu-core/syntax,yu-core/pdf --bin yulang --bin yulang-lsp
```

保存済みのプログラムを開いたときと保存したときに、実行前の検査で得た命令を
[利用者のキャッシュ](../../README.ja.md#保存したプログラムを繰り返し実行する)に書き出すことがある。
依存ファイルを含めてディスク上の本文と照合する。未保存の編集や補完中の入力は書き出さない。
診断とホバーのための情報は、開いている文書ごとにメモリに保つ。

長い組版用の前置部を含む原稿には release 版を使う。
[構文解析の上限](../../crates/yu-syntax/src/nesting.rs)は消費したスタックのバイト数に基づく。
同じ入力でもデバッグ版では入れ子が深い箇所で `nesting too deep` が出る場合がある。

- 開いたファイルの全文と差分を UTF-16 の位置で受け、版ごとに解析する。
  通常のコンパイルと共通の構文木、名前解決と型推論を使う。原稿を実行しない。
- `publishDiagnostics` で構文エラーを検出したファイルの診断を原文順に知らせる。
  閉じ括弧が二つ足りない場合は同じ位置に二件表示する。名前や型のエラーは先頭の一件を返す。
  保存済みの子の診断はその子の位置に表示する。子を保存すると、そのパスを
  モジュールの候補として調べた原稿も再解析する。足りなかった章を新しく保存した場合や、
  同名の候補が増えた場合も、親の本文を編集せずに診断を更新できる。
  親原稿を開いている間は、埋め込んだ章を親の前置部のもとで診断する。
  章の未保存の変更も反映し、親を閉じるか同じ章を複数の親で開くと単体の診断に戻る。
  サーバーに保存通知が届かない外部の変更は監視しない。
- `documentSymbol` で Yumark の見出しを一覧する。末尾原稿とブロック引用の構文木から
  題名と ID を取り出す。例えば `#:intro 導入` の下に `### 測定` を置くと、
  「導入」の子に「測定」が並ぶ。見出しを選ぶと題名に移動し、題名が空なら ID を選ぶ。
  同じ深さかより浅い次の見出し、またはその文書の末尾までが一つの節になる。
  引数に書いたブロック文書は、その中で階層を数え直す。
  doc コメント、文字列、コードフェンスの中の見出しは含めない。
  階層に対応しないクライアントには親の題名を `containerName` に付けて返す。
- `definition` で定義へ移動する。別の章のラベルも対象になる。
  未保存の子の中で移動先の位置を保証できないときはジャンプを保留する。
  `hover` は推論した型や明示された型を表示し、型を取得できないときは名前の種類を表示する。
  関数内の局所変数は宣言と参照の両方が対象になる。例えば `my c = 10200` と書くと、
  内側のブロックから参照した `c` にも `int` と表示する。同じ名前を宣言し直すと、その宣言の型に切り替わる。
  標準ライブラリの公開関数を呼び出す位置では、定義元、宣言の引数、取得できる場合は推論型を表示する。
  例えば `std::int::div` の `div`、別名で読み込んだ関数、原稿の `\contents()` が対象。
  ドットの後の名前には、その位置での型とレシーバーの型が付く。
  例えば `my xs = [1,2]; xs.first` の `first` は `opt int`、レシーバーは `list int`。
  メソッドにさらに引数を渡す場合は、ドットで選んだ時点の関数型を表示する。
  組み込みの標準ライブラリにはエディターで開けるファイル位置がないため、定義ジャンプの対象外となる。
- `completion` は現在の位置から見える宣言と標準ライブラリの値の前方一致。
  `xs.` や `xs.ma` ではレシーバーに適用できるフィールドとメソッドを型付きで表示する。
  標準ライブラリ、ローカルな構造体、role とハンドラーのメソッドが対象。
  レシーバーの型が決まらないときや無関係な構文エラーがあるときは候補が出ない場合がある。
  関数の引数では、必要な型と合うことが分かった同じファイルの値や引数を優先する。
  例えば `my f(n: int) = n` に続く `my g(a: str, z: int) = f(` では
  `z` を先に提案し、`a` も候補に残す。型が定まらない場合は優先順位を変えない。
  補完中の入力は別の構文木で検査し、元の診断とソース位置を保つ。
  `std::int::` の公開名や `use std::mark::` のパッケージを補完する。
  `.`、`:`、`\` を補完のトリガーとして通知する。開いている親原稿が一つに決まる章では、
  診断と同じバッファを使ってホバーと文書コマンドの補完を行う。
  `child::` や `\method::w` の位置では、そのモジュールの公開する値と参照名から選ぶ。
  再公開の別名を含め、非公開の名前や複数の宣言を指す曖昧な名前は候補から除く。
  Yumark の `\名前` と `[本文]:名前` では、原稿で開いた標準モジュールの値や別名も候補になる。
  例えば `\conte(` の名前の末尾から `contents` を選ぶと `\contents(` に変わる。
  閉じ括弧が欠けている診断は `)` を入力するまで残る。
  `semanticTokens/full` は宣言、引数、関数、型、名前空間、ラベルなどを区別する。

現在の単体解析は file URI ごとに一つの原稿を入口とし、依存先はディスクから読む。
入力途中には構文木から得られた情報だけを表示できる場合がある。
ワークスペース全体の索引とリネームは含まない。

## 参照と文献の検索

`textDocument/references` は開いている原稿と解析済みの依存先にある、同じ宣言を指す
箇所を返す。子の内容が親を解析したときと異なる間は、古い位置への移動を抑止する。
`includeDeclaration` で定義位置を含めるかを指定できる。

[文献の見本](../../examples/yumark_sources/)の `main.yu` と `refs.bib` を同じサーバーで開く。
`\bib("check")` のキーにカーソルを置いて次の操作を試せる。短縮形の `\bib:check` にも対応する。

- `completion` はカーソルの手前までを前方一致で検索し、キー全体を置き換える。
  短縮形では識別子として書けるキーだけを表示する。ハイフンなどを含むキーも探すには
  `\bib("")` の引用符の間で補完する。未保存の改名やファイルを閉じた操作を反映する。
- `hover` は同名の項目があるファイルを表示する。`references` は本文の同名の引用を
  返す。宣言を含めると文献側のキーも返す。文献側からも本文へ移動できる。
- 同じディレクトリで開いた `.bib` と `.toml` を対象とする。資料側では構文エラーを
  通知し、キーと項目名を色分けする。ディレクトリの走査やファイルの自動読込は行わない。

この検索は文字列で直接指定した引用に限る。式、文字列のエスケープや展開は扱わない。
実際の出典は `resource` のハンドラや書式関数に依存する。開いた資料に同名の項目があれば
使われないものも列挙し、特定の項目に `definition` で直接移動することはしない。
未登録の引用や書誌の内容は組版時に検査する。

```sh
cargo test --locked -p yulang-lsp
cargo build --locked --release -p yulang-lsp
python3 -B tools/census/yulang_lsp.py "${CARGO_TARGET_DIR:-target}/release/yulang-lsp" --formulas
```

最後の検査は実プロセスを起動し、和文・補助平面の文字・CRLF を含む文の部分編集、
型エラーと回復、古い版の無視、子の新規保存と修正、同名の候補が増えたときの診断、
実原稿の式への移動、終了までを再現する。
`--formulas` は別行の数式 100 個を含む原稿で、前置部の型表示と定義への移動、
本文の編集と取り消しも検査する。

## Neovim 0.11 の例

`server` はビルドした実行ファイルの絶対パスに書き換える。次の設定では
`.yu` と見本の文献ファイルを開くとサーバーに接続する。文献の名前は原稿に合わせて選ぶ。
挿入モードで Ctrl+Space を押し、
Ctrl+N と Ctrl+Y で補完候補を選んで確定する。通常モードの K で型を表示し、
F12 で定義へ移動する。Shift+F12 で参照一覧を開く。

```lua
local server = "/path/to/yulang/target/release/yulang-lsp"
vim.api.nvim_create_autocmd({"BufRead", "BufNewFile"}, {
  pattern = {"*.yu", "refs.bib", "refs.toml"},
  callback = function(ev)
    if ev.file:match("%.yu$") then vim.bo[ev.buf].filetype = "yulang" end
    local id = vim.lsp.start({name = "yulang-lsp", cmd = {server}, root_dir = vim.fn.getcwd()})
    if not id then return end
    vim.bo[ev.buf].completeopt = "menuone,noselect"
    vim.lsp.completion.enable(true, id, ev.buf)
    local opts = {buffer = ev.buf}
    vim.keymap.set("i", "<C-Space>", vim.lsp.completion.get, opts)
    vim.keymap.set("n", "K", vim.lsp.buf.hover, opts)
    vim.keymap.set("n", "<F12>", vim.lsp.buf.definition, opts)
    vim.keymap.set("n", "<S-F12>", function()
      vim.lsp.buf.references({includeDeclaration = true})
    end, opts)
  end,
})
```

Neovim と Python の pynvim があれば、個人の設定やプラグインを読み込まずに再現できる。
検査は一時ディレクトリの複製で行う。

```sh
python3 -B tools/census/yulang_nvim.py "${CARGO_TARGET_DIR:-target}/release/yulang-lsp"
```
