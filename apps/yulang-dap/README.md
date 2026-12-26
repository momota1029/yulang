# Yulang デバッグサーバー

保存済みの `.yu` を開き、行にブレークポイントを置いて実行する。
[言語サーバー](../yulang-lsp/README.md) と別に、デバッグ開始時に一つのプロセスを起動する。
[Debug Adapter Protocol](https://microsoft.github.io/debug-adapter-protocol/overview) を標準入出力で使う。

## VS Code で試す

このソースからビルドした [VS Code 拡張](../vscode/README.md#development) を使う。
信頼できるフォルダーを開き、次の内容を `main.yu` に保存する。

```yulang
my twice x =
    my y = x + x
    y
say "開始"
my answer = twice 21
say answer
```

1. 5 行目の左端をクリックし、F5 で **Yulang** を起動する。デバッグコンソールに「開始」が出て、呼び出しの直前で止まる。
2. F11 で関数に入る。2 行目に止まり、変数欄に `x` の値 `21` が見える。
3. F10 で次の文に進む。`y` の値は `42`。ウォッチやデバッグコンソールでも変数名を指定できる。
4. Shift+F11 で呼び出し元の 6 行目に戻る。F5 で再開すると `42` が一度だけ出る。

起動時に止めたいときは、`.vscode/launch.json` の `configurations` に次の設定を加える。

```json
{
  "name": "Yulang",
  "type": "yulang-yumark",
  "request": "launch",
  "program": "${file}",
  "args": [],
  "stopOnEntry": true
}
```

## ほかのエディターで使う

リポジトリ直下で `cargo build --release --locked -p yulang-dap` を実行する。
DAP クライアントの実行ファイルに `target/release/yulang-dap` の絶対パスを指定する。
Windows では末尾に `.exe` が付く。サーバーの起動引数は不要。

`initialize` の応答後に `launch` で `program` にファイルパスを渡す。
`args` は文字列の配列で、プログラム内では `args::get()` で読める。
`initialized` イベントを受けてから `setBreakpoints` と `configurationDone` を送る。
ここで `launch` の応答が返り、実行が始まる。
終了時は `terminated` を受けて `disconnect` を送る。

## 対応範囲

- 起動時に読み込んだ本文を検査し、レジスタ実行器が扱える場合に実行する。
  対象外のコードは起動時に診断する。編集後は保存してデバッグを開始し直す。
- 停止位置は入口ファイルの初期化、文、単一式の関数本体。空行、コメント、読み込んだ子ファイルなど、停止位置のない行は未確認として返す。
  同じ行に複数の文があれば、それぞれで止まる。実行中の一時停止は次の停止位置で効く。
- 変数と引数は読み取り専用。使われた捕捉変数や初期化済みのセルも表示できる。
  セルの内容は `&x` の名前で表示する。大きい値は省略する。遅延引数の強制、任意の式の評価、条件付きブレークポイント、既存プロセスへの接続は扱わない。
- 実行時は REPL と同じ `Host::Preview` を使う。引数とコンソール出力を扱い、実行中のファイル操作、通信、時計は利用できない。
  入力ファイルと依存モジュールはコンパイル時にディスクから読む。

[実装と核の範囲](../../notes/design/2026-12-26-debug-adapter.md)も参照。

## 検査

```sh
cargo test --locked -p yulang-dap
cargo build --locked -p yulang-dap
python3 -B scripts/dap-smoke.py "${CARGO_TARGET_DIR:-target}/debug/yulang-dap"
```
