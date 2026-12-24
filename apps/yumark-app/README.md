# Yumark アプリを動かす

[本の見本](examples/book.yu)では、中央で原稿を書き、右側の Inbox で章を追加したり目次を編集したりできる。
画面は Yumark で書き、操作と親の handler は Yulang で書く。登録した操作は MCP クライアントからも呼び出せる。
Rust ライブラリと CLI で画面の木を検査できる。fuzukue の試作版は同じ木を GPUI で表示する。
両者の役割は[アプリの設計メモ](../../notes/design/2026-12-19-yumark-app.md)を参照。

[ブラウザ用の HTML を作る](web/README.md)と、最初の画面を計算済みの状態で配布できる。
組版用の[球面の分散](web/paper/main.yu)と[三角形の面積](web/paper/area.yu)では、
通常の Yumark 組版で図と数式を作り、選択に応じて変わる部分だけを切り替える。
アプリ版の[球面の分散](examples/variance.yu)はボタンを押した後の結果も HTML に含める。
[ログ集計](examples/latency.yu)では、下限やログを変更したときにブラウザ内で再計算する。

## 試す

リポジトリのルートで実行する。各コマンドは独立したセッションを作る。

```sh
book=apps/yumark-app/examples/book.yu
cargo run --locked -p yumark-app -- show "$book"
cargo run --locked -p yumark-app -- click "$book" add add
cargo run --locked -p yumark-app -- serve "$book"
```

`show` は初期画面、`click` は指定したボタンを順に押した後の画面を JSON で表示する。
2 回押すと版は 3 になる。［作業］の目次と［章一覧］には「第1章」「第2章」の 2 行が並び、
［作業］には「追加　第2章」と表示される。
次に押すボタンには「第3章」が入っている。

`serve` は標準入力を待つ。手動で試す場合は次の 5 行を送る。
同じプロセスに接続している間、原稿と目次はメモリ上に残る。標準入力を閉じると終了する。

```jsonl
{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-11-25","clientInfo":{"name":"author","version":"1"},"capabilities":{}}}
{"jsonrpc":"2.0","method":"notifications/initialized"}
{"jsonrpc":"2.0","id":2,"method":"tools/list"}
{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"add_chapter","arguments":{"title":"序論"}}}
{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"undo_chapter","arguments":{"count":1,"confirm":true}}}
```

`tools/call` の成功時は `content[0].text` に版と画面全体を JSON 文字列で返す。
章を追加した後に、アプリのソースでボタン名や `add_chapter` の本体を書き換え、次の操作で確かめられる。
`tools/list` と `tools/call` の直前にファイルを読み直す。操作一覧や説明が変わると
`notifications/tools/list_changed` が応答に先立って届く。
読み込みに失敗すると標準エラー出力に診断を出し、その要求も直前の正常な版で処理する。

通信の対象は MCP 2025-11-25 の[初期化](https://modelcontextprotocol.io/specification/2025-11-25/basic/lifecycle)、
[標準入出力](https://modelcontextprotocol.io/specification/2025-11-25/basic/transports)、
[ツール](https://modelcontextprotocol.io/specification/2025-11-25/server/tools)と ping である。

## 中央の作業領域と右側のタブを定義する

[見本の末尾原稿](examples/book.yu)では、原稿と目次に別々の編集操作を割り当てる。
章の追加や取り消し、目次の編集で原稿の本文は変わらない。

```yu
\workspace{
# 原稿
\editor("manuscript", model.body, "edit_manuscript")
}

\inbox("tasks")[作業]{
\row("actions"){
\button("add", "add_chapter", next_chapter)[章を追加]
}

\editor("status", model.note)

# 目次
\editor("outline", toc, "edit_outline")
}

\inbox("chapters")[章一覧]{
\editor("chapters-list", toc)
}
```

`\workspace{…}` は空の作業領域からアプリを起動する入口を宣言し、中央に表示する内容を指定する。
中央には何も置かず、`\workspace{}` とだけ書いてもよい。
ファイルやフォルダを起点に作業領域を開く機能は今後追加する予定である。

`\inbox("tasks")[作業]{…}` は、ID が `tasks`、見出しが「作業」のタブを右側に加える。
タブを何個でも宣言できる。fuzukue は選択中のタブの内容だけを表示する。

この構成では文書の直下に `workspace` を一つと、必要な数の `inbox` を置く。
通常の部品はどちらかの中に入れる。タブと部品の ID は画面全体で一意にする。
`workspace` と `inbox` を使わず、従来どおり `column` などを直接並べることもできる。

## fuzukue で本を書く

fuzukue の環境変数 `FUZUKUE_YUMARK_APP` に `yumark-app` の実行ファイルの絶対パスを指定する。
左下の［本］を選ぶと、fuzukue に同梱した見本が直接起動する。手元に `book.yu` を用意する必要はない。

1. 中央の原稿に本文を書く。
2. 右の Inbox で［作業］を選び、［章を追加］を押す。
3. 同じタブの目次に「序章」と「本文」を 2 行で入力する。「目次を編集」と表示される。
4. ［章一覧］に切り替えると、編集後の 2 行を読み取れる。

左の［＋］で空の作業領域を追加すると、別の一冊を書き始められる。
左のタブで元の作業領域に戻ると、原稿と目次が残っている。
この本の見本を `desk` で起動したときは作業領域をメモリ上だけに保持する。作業領域を閉じた後に原稿や目次を復元する機能はない。

### 作業領域のチャットから依頼する

［本］を開いたまま、画面下のチャットから「目次の末尾に『あとがき』を追加して」と送る。
AI が画面を読み、登録済みの操作を呼び出せるのは、その作業領域のチャットから依頼したときに限る。
別の作業領域を選択している間は画面の読み取りも操作もできない。共有を切り替えるボタンはない。

投稿には入力したメッセージだけを送り、アプリのソースは添付しない。
依頼を受けた AI が画面を読むと、中央の原稿と選択中の Inbox にあるエディタの確定値も渡る。
未反映の入力がある間は読み取りと操作を待つ。

最初の投稿で Toryo にその作業領域専用のスレッドを作り、以降の投稿も同じスレッドに送る。
fuzukue を終了してもスレッドは Toryo に残る。作業領域との対応はメモリ上に限られ、
起動し直したときに過去の投稿を読み戻すことはない。

### アプリを開発する

アプリの定義を編集するときは、手元の `book.yu` を開いて［アプリ］を選ぶ。
［ソース］で `[章を追加]` を `[新規章]` に変えると、本文と目次を保ったままボタンの表示が変わる。
左下の［本］が使うのは fuzukue のビルド時に取り込んだ定義であり、手元の編集は反映されない。

`\editor("manuscript", model.body, "edit_manuscript")` と
`\editor("outline", toc, "edit_outline")` はそれぞれ登録済みの操作を指定した入力欄である。
操作の入力型は `str` のフィールドを一つだけ持つ構造体にする。欄の全文がその項目に入る。
原稿は改行を含む本文をそのまま受け取る。目次では改行を章の区切りとし、空文字列で全章を消す。
追加時に章題に含めた改行も、目次を編集した時点で章の区切りになる。
`\editor("status", model.note)` は参照用である。
3 引数の表記はアプリの展開処理が直接の Yumark コマンドを認識して実装する。

### タブとアプリの通信

fuzukue は作業領域ごとに `yumark-app desk` をファイル引数なしで起動する。
`yumark-app desk` は標準入出力で UTF-8 の JSON を 1 行ずつ受け渡す。
クライアントは応答を受け取ってから次の要求を出す。

```jsonl
{"op":"reload","source":"…編集中のソース全文…"}
{"op":"click","revision":1,"id":"add"}
{"op":"edit","revision":2,"id":"outline","value":"序章\n本文"}
{"op":"edit","revision":3,"id":"manuscript","value":"川沿いの道を歩く。\n\n橋の下で鳥が鳴いた。"}
{"op":"call","revision":4,"name":"add_chapter","arguments":{"title":"付録"}}
```

最初の `reload` でアプリを作り、以降は同じ VM の状態を保って再読込する。
`click` は表示時の版とボタン ID を指定する。操作名と引数はその版の画面から取得する。
`edit` は表示したエディタの ID、`call` は登録名と入力オブジェクトを指定し、どちらも版を照合する。
成功応答は `revision`、`screen`、`tools` を持つ。失敗応答は `error` だけを持つ。
`screen` は画面全体の配列で、選択していないタブの内容も含む。`kind` が `workspace` の要素は
`children` を、`inbox` の要素は `id`、`title`、`children` を持つ。
失敗時には前回の画面と版が引き続き使える。入力上限は JSON に変換した後の 1 行 4 MiB。
応答上限は改行を含めて 8 MiB。ツールの説明やエスケープのために上限を超える場合も、
新しい操作と状態の確定前にエラーを返す。
標準入力を閉じるとタブの状態も終了する。別途起動した `serve` とは状態を共有しない。
実際にプロセスを 2 つ起動する[通信テスト](tests/desk.rs)で分離と復旧を確認できる。

## v3 でノートの状態を復元する

[ノートの見本](examples/studio.yu)では中央を `\workspace{\editor("manuscript", "")}` と宣言する。
fuzukue v3 がこの位置に原稿エディタを置く。原稿はホストが管理する。
右の［ノート］で編集するメモと、ボタンで増減する校正待ちの件数だけがアプリの状態になる。

```sh
cargo run --locked -p yumark-app -- desk-v3
```

`desk-v3` は `desk` と同じ 4 種類の要求に加え、`resume` でローカルのアプリ定義と保存済みの文字列の配列を受け取る。
次の例では `source` に `studio.yu` の全文を JSON 文字列として入れる。

```jsonl
{"op":"resume","source":"…手元の studio.yu の全文…","state":["図の番号を確認","1"]}
{"op":"click","revision":1,"id":"add"}
{"op":"edit","revision":2,"id":"memo","value":"図の番号と出典を確認"}
```

- 初回は `state: []` を渡すとアプリが初期値を決める。この例なら `["","0"]` になる。
  保存済みの配列で再開するときは直前の操作を繰り返さず、受け取った状態から画面を組み立てる。
  空でない配列が復元時に書き換わる場合は要求を拒否する。同一の定義での再開にはコンパイル済みのプログラムを使う。
- 成功時には `revision`、`screen`、`tools` と一緒に `state` を返す。上の 3 行目の応答なら
  `["図の番号と出典を確認","2"]` になる。失敗時には `error` と、直前の状態（起動前は `[]`）を返す。
- `revision` はプロセスごとに 1 から始まり、同じプロセスで再開しても一つ進む。
  クライアントはアプリ定義を手元で実行し、サーバーにはアプリの状態として `state` だけを保存する。
  サーバー側の保存版は別に照合し、競合時は確定済みの配列を `resume` に渡して画面を戻せる。

## 操作の定義と公開

次は見本から章の追加だけを抜き出した例である。

```yu
-- 目次に章を追加する。
struct chapter derives mcp::Input:
    -- 新しい章の題名。
    title: str

my add_chapter(ch: chapter) = outline::append ch.title

my tools() = mcp::tool "add_chapter" add_chapter
```

- `struct chapter {title:str} derives mcp::Input` とも書ける。構造体の doc はツールの説明、
  各フィールドの doc は JSON Schema の項目説明になる。入力は同一ファイル直下の
  型引数のない構造体で、全項目が必須。型は `str`、`int`（転送時は符号付き 64 ビット整数）、
  `bool` に限る。余分な項目と型違いは拒否する。
- 公開対象は同一ファイル直下の `my tools() =` に直接列挙した関数だけ。
  関数は型を明記した引数を一つ取る。ツール名と宣言から取り出す名前には ASCII 英数字と
  アンダースコアを使う。公開名は関数名と分けられる。
- [宣言の読み取り](src/declaration.rs)には既存の構文木を使う。
  [アプリの展開処理](src/derive.rs)が `derives mcp::Input` から
  `impl McpInput chapter` を生成し、ボタンから渡す値を型名と宣言順の項目に変換する。
  登録箇所には入力から構造体を組み立てて関数を呼ぶ処理を生成する。
  [MCP 用ライブラリ](yu/mcp.yu)と[画面の描画先](yu/screen.yu)を含め、通常の Yulang として型検査する。
  この展開は `yumark-app` に限定している。入力値や前の状態は VM の引数として渡す。
- 親の handler の内側で `tools()` を一度呼ぶ。見本の `book` は
  `outline::append` を受けて章を追加し、`activity::notice` をさらに上の `collect_notices` へ送る。
  `mcp::state()` で直前の文字列リストを受け取り、`show_app` に次の状態と文書を渡す。
  本の見本ではリストの先頭に原稿の全文を置き、続けて章題を一つずつ入れる。
  通知はその操作の画面にだけ表示する。原稿も目次もファイルには書き出さない。

## ホストから使う

[App](src/lib.rs) の所有スレッドで各操作を順に実行する。CLI は 32 MiB のスタックを使う。

| 入口 | 動作 |
| --- | --- |
| `App::new(source)` | 原稿を検査し、初期画面と公開操作を用意する |
| `screen()`、`revision()`、`tools()` | 現在の木、画面の版、ツール一覧を読む |
| `click(revision, id)` | 表示時の版を照合し、ボタンの操作名と型付き引数を使う |
| `edit(revision, id, value)` | 表示時の版と編集操作を照合し、エディタの全文を渡す |
| `call(name, arguments)` | 名前付きの JSON 入力を検査し、ボタンと共通の経路で実行する |
| `reload(source)` | 差分コンパイラで候補を検査し、同じ状態から画面を作り直す |

操作ごとにコンパイル済みのプログラムを実行し、画面全体を生成する。
操作と再読込が返す `Change` には、新しい版、[画面の差分](src/screen.rs)、ツール一覧の変更有無が入る。
差分を先頭から適用する。位置は適用時点の子の添字を 0 から並べたもの。
同じ親の下で ID を保つ部品は移動できる。別の親へ移る場合は削除と挿入になる。
`Editor` は ID と表示値、任意の操作名を持つ。文字入力、選択、IME の履歴はホストが扱う。

実行エラー、重複 ID、不正なボタン、再読込による状態の書き換えがあれば、候補を破棄する。
再読込と操作の成功はそれぞれ版を一つ進める。古い画面に対するクリックは拒否する。

## 利用範囲と検査

信頼できるローカルのアプリで試す。ホストが指定された原稿を読み、VM には `Host::Preview` を渡す。
アプリからファイルやネットワーク、時計を直接利用できない。実行時間とメモリ総量の隔離はない。
標準出力は内部の画面通信に使うため、アプリにデバッグ用の `print` を追加すると検査に失敗する。
`serve` の MCP クライアントにはエディタの値やボタンの引数を含む画面全体が渡る。接続先と表示内容に注意する。

MCP の受信 1 行と VM の出力はそれぞれ最大 1 MiB。画面は 4,096 ノード、
入れ子 32 段、状態は文字列 4,096 個まで。再起動後の状態の復元には、ホストに保存した配列と `desk-v3` の `resume` を使う。

```sh
cargo test --locked -p yumark-app
```

[アプリの検査](tests/app.rs)ではボタンと MCP の共通経路、二段の handler、失敗時の状態、
再読込と差分を調べる。[標準入出力の検査](tests/stdio.rs)では実際の子プロセスへ接続し、
説明の更新、壊れた原稿の修復、章の保持を確認する。
