# 章8 エラー・標準ライブラリの境界

状態の凡例は [README](README.md)。この章は、`error` の使い方（宣言は章5.7）と、**言語と標準ライブラリの境界**を扱う。
標準ライブラリの個々の API（`list`、`str`、`file` など）の仕様は、この `spec/` の対象外。ここでは「何が言語で、何が std か」だけを決める。

## 8.1 エラーは名指しで捕まえる　〔仮採用〕

```yuami
my read_text_or_label path = catch read_text path:
    io_err::not_found _, _ -> "(missing)"
    io_err::denied _, _ -> "(denied)"
    value -> value
```

- エラーは **effect として流れ**、`catch` の arm で operation 名を書いて**名指しで**捕まえる。
- 型を消去した catch-all（`catch _ -> ...`）や、任意の `Display` を実行時に dispatch する仕組みは**ない**。anyhow 風の境界は意図的に提供しない。
- 各エラーは effect 行の中で具体的な型を保つので、発火元と handler を型から特定できる。

### 回復できない異常終了　〔確定〕

[範囲外アクセス](03-expressions.md) と [値を受け取れなかった参照の読み出し](04-types.md) は、
プログラムを異常終了させる。どちらも operation を起こさず、継続は再開できない。
`catch` の操作の腕にも通常終了の腕にも入らず、`wrap` で値を取り出すこともできない。

出典は 2026-12-13 のユーザーの決定。

## 8.2 `fail`　〔仮採用〕

```yuami
my missing path = fail (io_err::not_found path)
```

- `fail` は prelude の prefix 演算子で、`\e -> e.throw` と同じ。特別な構文ではない（`e.throw` と書いても動く）。
- エラー値を effect として送り出すときに使う。読みやすさのために選ぶ。

## 8.3 `wrap`: エラー effect を値に閉じる　〔仮採用〕

```yuami
my wrapped = io_err::wrap: read_text path
case wrapped:
    result::ok text -> text
    result::err err -> err.show
```

- `E::wrap` は、引数の thunk が起こす `E` の effect を捕まえて、`result _ E` を返す。

## 8.4 `from` と `up`: エラーを集約する　〔仮採用〕

```yuami
pub error app_err:
    file from io_err
    parse from parse_err

my read_and_parse path =
    app_err::up:
        my text = read_text path        // [io_err]
        parse_json text                 // [parse_err]
    // block 全体の effect は [app_err]
```

- `from` 付きの variant は、narrower なエラーを包む variant と、そこへの変換規則（章6.5 の cast）を作る。
- `E::wrap` は、リンクされた narrower なエラーも同時に捕まえる。
- `E::up` は、narrower なエラーを `E` の effect に変換する handler。

出典: `main:web/docs/ja/reference/errors.md`

## 8.5 言語と標準ライブラリの境界　〔線引きは確定〕

| 言語（`spec/` の対象） | 標準ライブラリ（対象外） |
| --- | --- |
| 構文、`mod` / `use`、可視性、型、`act` / `catch`、`role` / `impl`、`cast`、`error` 宣言の展開 | `list`、`str`、`opt`、`result`、`file` などのデータ型と API |
| 演算子の**宣言の仕組み**（章1.5） | **標準の演算子表**（`+`、`==`、`and` など）。prelude が定義する |
| effect と handler の意味 | `sub` / `return`、`last` / `next` / `redo`（`std::control::flow`）、`nondet`、`junction`、`throw` |
| `Fold` を使う `for` の構文 | `Fold` role と range |

- 通常の entry file は、prelude を暗黙に import する（`use std::prelude::*`）。prelude を無効にする設定もある。
- `sub`・`return`・`last` などは**予約語ではなく**、prelude が再公開する名前（章3c）。
- 標準ライブラリの安定性は段階が分かれる（stable / provisional / experimental）。
- 言語の構文が前提にする std の最小限（`Fold`、`Index` など）は、`spec/` に書く（確定, 2026-11-04）。
- 標準 API の仕様（file、server、instant など）は、この `spec/` に**取り込む**（確定, 2026-11-04）。素材は `main:spec/2026-07-01-*`、`2026-07-02-*`。章は標準ライブラリの章として後で立てる。

出典: `main:web/docs/ja/reference/std/index.md`、`main:web/docs/ja/reference/errors.md`

### 標準モジュールの互換性　〔確定、2026-12-15〕

この仕様に個別の記載がない標準モジュールでは、Y2 の公開宣言と再公開を名前解決・型検査の基準とする。0.2.0-preview で設計を変更した箇所は新しい規則に従う。

`std::control::var` は prelude と同じ `var` と `ref` を公開する。両方を開いても各宣言の identity は一つである。
[章4.6](04-types.md) に従い、`ref` の field は `run` のみとし、旧 `ref_update` と `update_effect` は公開しない。

出典はユーザーの決定（2026-12-15）、`main:lib/std/` の公開宣言と再公開、および [prelude](../lib/std/prelude.yu)。

[文字列モジュール](../lib/std/text/str.yu)の `std::text::str::ref` は、
文字列参照用の `lines` と `replace_once` を定義する場所に限る。型注釈には使えない。
文字列参照の型は `ref 'e str` と書く（確定、2026-12-17 の[ユーザー決定](../notes/questions/text-reference-companion.md)）。

標準環境の `char` は書記素一個を表す不透明な型である。
`std::text::str::index_raw : str -> int -> char` は 0 から数えた添字で一個を取り出す。
負の添字と末尾以降は `index_range_raw` と同じ範囲外エラーになる。
[パーサの `item()`](09-parser-dsl.md) も同じ型を返す。文字列には `.to_string` で戻せる。
〔確定、2026-12-27 のユーザー決定、[§6.2](06-roles.md) と固定版 Y2 の `lib/std/text/str.yu`〕

### `std::control::task` の協調実行　〔確定、2026-12-26〕

出典は 2026-12-26 の設計者の決定と [第5章](05-effects.md) の継続、効果の保護。
`use std::control::task::*` で使える。以下の `task` はこのモジュールの効果を表す。

| 呼び出し | 戻り値と実行順 |
| --- | --- |
| `run: body` | `()` を返す本体の `task` を扱う。空の待ち行列で開始し、全ての仕事が終わると `()` を返す。他の効果は外側に残る。 |
| `fork()` | 親は `true` を受け取って続行する。同じ継続を子として待ち行列の末尾に置き、順番が来たら `false` を返す。 |
| `yield()` | 今の仕事の続きを末尾に回し、先頭の仕事を再開する。ほかに仕事がなければそのまま続ける。戻り値は `()`。 |

一つの仕事が本体の末尾に達すると、その仕事が終わる。待つ仕事があれば先頭から再開する。
`run` の入れ子はそれぞれ別の待ち行列を持つ。処理系による途中の割込みはない。

```yuami
use std::control::task::*

run:
    if fork():
        say "A1"
        yield()
        say "A2"
    else:
        say "B1"
        yield()
        say "B2"
```

表示順は `A1`、`B1`、`A2`、`B2`。核で扱う順序と実装の範囲は
[協調実行と並行処理の設計](../notes/design/2026-12-26-structured-tasks.md)を参照。

### `std::time::clock`　〔確定、Y2 の公開契約〕

`std::time::clock::now` の型は `() -> [std::time::clock] std::time::instant`。公開された `instant` の `epoch_nanos: int` は Unix epoch からの経過ナノ秒数を表す。時刻を読むのは要求がユーザーの handler を通過してホストに届いた時点である。handler は明示的に構築した `instant` で再開できる。ホストに時計がないときもこの捕捉は可能で、捕捉されなかった要求を実行したときに `yulang.unsupported-host-capability` となる。

出典は `main:lib/std/time.yu`、`main:spec/2026-07-02-instant.md`、`main:tests/yulang/cases.toml` の `clock_now_native`、`clock_now_unsupported_host`、`clock_mock_now_handler`、`std_time_clock_now_public_signature`。

### `std::io::file` の分割読込み　〔確定、2026-12-20〕

`std::io::file::read_chunk path start size` は UTF-8 のテキストファイルを読み、
`(文字列, 次のバイト位置)` を返す。開始位置は先頭を 0 とするバイト数で、
次の位置は開始位置に返した文字列のバイト数を足した値である。
正の `size` はバイト数の目安である。文字の途中で区切らず、先頭の 1 文字が収まらないときは
その文字まで読む。末尾以降では `("", start)` を返す。負の位置、0 以下のサイズ、
UTF-8 文字の途中からの開始、読めないデータは `io_err` で扱う。
後ろに不正なバイトがあるときは正常な部分を先に返し、続きの読込みでエラーを伝えられる。

`std::io::file::fold_lines path z f` は `read_chunk` で分割して読み、
各行に `f 状態 行` を順番に適用する。正常な入力での行の区切りと順序は
`(std::io::file::read_text path).lines.fold z f` と同じである。
LF は直前の行に含め、最後の断片は空でも 1 回渡す。読めない行では `io_err` が起こり、
それまでに処理した行の効果は残る。途中で終了した場合は以降の行を処理しない。
継続を再開すると同じ読取り位置から続ける。実行中に対象ファイルが変化した場合は保証しない。

出典は 2026-12-20 の持ち主の決定（両 API、位置とサイズ、UTF-8、途中終了と再開）と
[文字列の行](../lib/std/text/str.yu)の既存の規則。

### `std::io::float_rows` の一時保存　〔確定、2026-12-20〕

[float_rows](../lib/std/io/float_rows.yu) は実行中に浮動小数点数の行を保存し、
行番号で取り出すホスト効果である。

| 操作 | 型 | 動作 |
| --- | --- | --- |
| `create` | `() -> int` | 空の表を作り、その実行内で新しい整数 ID を返す |
| `push` | `(int, list float) -> unit` | ID の表の末尾に空でない 1 行を追加する。最初の行で幅を決め、以後は同じ幅を要求する |
| `get` | `(int, int) -> list float` | ID と 0 始まりの行番号を受け取り、保存した行をそのまま返す |
| `close` | `int -> unit` | ID の表を破棄する |

ホストは一定量を超えるデータを一時ファイルに退避する。実行を終えた時点で
閉じていない表も破棄する。継続を再開してもホストの表の状態は巻き戻らない。
空の行、幅の不一致、無効な ID（破棄済みを含む）、範囲外の行番号、
一時ファイルの操作の失敗で異常終了する。

出典は 2026-12-20 の持ち主の決定（数値行の一時保存、4 操作と寿命、再開、異常終了）。

### `std::io::hdf5` の表と保存　〔確定、2026-12-24〕

HDF5 の表に対する操作は専用のホスト効果である。ネイティブ版で明示的に有効にすると、
利用者の handler を通過した要求をホストで処理できる。開いた表は一回の実行に属する。
行または範囲を指定して読み書きできる。

新しいファイルは保存を明示し、書き込みを完了したときにだけ残す。
既存の出力先を置き換えない。操作の失敗で実行を中止する。
終了時には、開いたままの表と未保存の出力を破棄する。

疎行列のグループを直接開くとき、同じ座標が複数回現れたら中止する。
値の種類や一致、不一致による例外は設けない。

出典は 2026-12-24 の持ち主の決定（専用のホスト効果、ネイティブ版での有効化、
表の寿命、行と範囲の入出力、明示的な保存、失敗時と疎行列の座標重複時の中止）。
核では章 5 の要求と再開を用いる。ホストでの表の管理と値の受け渡しについては
[表の更新と保存のモデル](../lean/Yulang/Hdf5Tables.lean)を参照。

### `std::io::read_stream` の連続読み出し　〔確定、2026-12-24〕

ローカルの gzip ファイルと SRA ファイルを先頭から順に読む専用のホスト効果。
ネイティブ版で明示的に有効にすると、利用者の handler を通過した要求を
ホストで処理できる。gzip は展開したテキストを読み、SRA は指定したローカルファイルを
NCBI の `fasterq-dump` に渡して FASTQ として読む。通常の FASTQ は既存の
[`file` の分割読込み](../lib/std/io/file.yu)でも読める。

開いた入力は一回の実行に属し、終了時には開いたままの入力も閉じる。
読み出しの失敗で実行を中止する。

出典は 2026-12-24 の持ち主の決定（専用の読み取り効果、有効化、対象と変換、
実行ごとの管理、終了時の解放と失敗時の中止）。核では章 5 の要求と再開を用いる。
入力の順序と終了については[連続読み出しのモデル](../lean/Yulang/ReadStreams.lean)を参照。

### リストの操作と範囲の選別　〔確定、2027-01-02〕

出典はユーザーの言語設計判断（リストの5操作と範囲の `filter`）。

- `xs.len` は要素数を返す。`xs.reverse` は要素を逆順に並べたリストを返す。
- `xs.enumerate` は先頭を0とする `(位置, 要素)` のリストを返す。
- `xs.zip ys` は同じ位置にある要素の組を先頭から順に並べ、短い方の末尾で止まる。
- `xs.filter p` は各要素について順に `p` を評価し、真になった要素を重複も保って並べたリストを返す。
  範囲でも使える。走査順は [§3c.1](03c-control.md) の `Fold` に従う。

### Fold による検索とリストの和　〔確定、2027-01-02〕

出典はユーザーの言語設計判断（JavaScript の配列操作のうち junction と重複しないもの、
`fold` による検索と和、統計用の和との選び分け）。

- `xs.find p` は条件を満たす最初の要素を、`xs.find_index p` はその0始まりの位置を
  `just` で包んで返す。先頭から順に各要素を1回ずつ調べ、最初に真になったところで止まる。
  見つからない場合は、空リストの場合も含めて `nil` を返す。
  位置は [§3c.1](03c-control.md) の `Fold` の走査順で数える。文字列の `find` は従来の部分文字列検索を使う。
- リストのリストの `xss.sum` は、空リストを初期値に `+` で先頭から順に1段だけ連結する。
  外側が空リストなら結果も空リストになる。`xs.map(f).sum` で各要素から作ったリストを連結できる。
  列挙には既存の `f(each xs).each.list` を使う。
- `use std::stats::methods::*` があるときは、同じ原稿内でも要素型に応じて `.sum` を選ぶ。
  数値列には既存の統計用の和を使い、要素がリストなら連結する。

### `std::data::map` と `std::data::set`　〔確定、2026-12-24〕

出典は 2026-12-24 のユーザー決定（順序付きの永続コレクション、効果のある
比較関数と呼び出し順、重複時の置き換え、公開操作、一般の `Fold`）。

`empty` はキー二つを取る比較関数を保存し、空の値を返す。`less a b` が真なら
`a` が `b` に先行する。同じキーの間で一貫した順序を与える比較関数を使う。
探索で訪れた節ごとに、まず探すキーと節のキーをこの順で比較する。真なら左へ進む。
偽のときだけ逆向きに呼び、真なら右へ進む。両方が偽なら同じキーを表す。
回転、削除時の後継の選択、走査で比較関数を呼ばない。

| 操作 | map | set |
| --- | --- | --- |
| `insert` | キーと値を追加した新しい map | 要素を追加した新しい set |
| `remove` | キーを除いた map | 要素を除いた set |
| `get` | 保存した値の `opt` | 保存した要素の `opt` |
| `contains` | キーの有無 | 要素の有無 |
| `size` | 保存した組の数 | 要素数 |
| `from_list` | 比較関数と組の列から作る | 比較関数と要素の列から作る |
| `to_list` | 昇順の `(キー, 値)` の列 | 昇順の要素の列 |
| `fold` | 昇順に `(キー, 値)` を渡す | 昇順に要素を渡す |

空の値の構築時には比較を行わない。`from_list` は列の先頭から順に挿入する。
同じキーを挿入すると、キーそのものも含め後から渡した方が残る。
見つからない場合の `get` は `nil` を返し、`remove` で内容は変わらない。
`insert`、`remove`、`get`、`contains`、`from_list` には比較の効果が残る。
`size` と `to_list` は純粋であり、`fold` は各段の畳み込み関数の効果を持つ。
以前の値は変更されない。比較が中断した場合も、同じ継続を複数回再開した場合も
元の値を引き続き使える。比較が外部に出した効果の扱いは [§5](05-effects.md) に従う。
`for`、`map`、`each` については [§3c.1](03c-control.md) の `Fold` の走査順に従う。

### `std::io::net` のローカル TCP　〔確定、実験機能、2026-12-24〕

通常のネイティブ実行では [`net::listen`](../lib/std/io/net.yu) が
`127.0.0.1` で待ち受ける。ポートに 0 を指定でき、`listener.port` は
実際に割り当てられたポート番号を返す。`listener.accept()` は一度制御を移し、
相手が送信を終えた接続ごとに同じ継続を再開する。受け取った全バイトが
`request.payload` である。応答はその接続にバイト列を書き出して閉じる。
同じ応答枠を再度使うと `server::respond` は `result::err net_err::closed` を返す。

利用者のハンドラは [§5](05-effects.md) に従い、実行環境より先に操作を捕捉できる。
モックの二つの入力は従来通りで、プレビュー、未対応ホスト、モックでは実通信をしない。
自然終了、タイムアウト、過負荷時の制御はこの実験の範囲外である。

出典は 2026-12-24 のユーザー決定（Y2 のローカル実験の復活、接続単位の再開）、
固定版 Y2 `docs/language/server-resource-contract.md` の Request / Response Policy と
Native Socket Startup Slice。[実行境界と核の範囲](../notes/design/2026-12-24-native-requests.md)を参照。

### `std::io::env` の取得　〔確定、2026-12-24〕

[`std::io::env::get name`](../lib/std/io/env.yu) は変数名を `str` で受け、
実行中のプロセスの環境を読む。値があれば `just` に文字列を入れ、
空の値も `just ""` で保持する。変数がなければ `nil` を返す。
値を UTF-8 に変換できなければ `env_err::failed str` で捕捉できる。
操作 `std::io::env::env::lookup` は名前を受け取り `result (opt str) env_err`
を返す。プレビューと未対応ホストは実際の環境を読まない。

出典は 2026-12-24 のユーザー決定（通常のネイティブ版、環境変数の取得は
`opt`、失敗は捕捉可能）と [§5 の操作と捕捉](05-effects.md)。
[実行境界と核の範囲](../notes/design/2026-12-24-native-requests.md)を参照。

### `std::io::http` の送受信　〔確定、2026-12-26〕

出典は 2026-12-24〜26 の設計者の決定、[§5](05-effects.md) と
[ホスト要求の核](../lean/Yulang/NativeRequests.lean)。以下の `bytes` は
`std::text::bytes::bytes` を指す。

[HTTP モジュール](../lib/std/io/http.yu) の `get url headers` と
`post url headers body` は HTTP または HTTPS の一回の要求を行う。
`url` は `str`、`headers` は `list (str, bytes)`、`body` は `bytes`。
ヘッダー値に UTF-8 への変換を要求しない。同名のヘッダーを複数扱える。
応答のヘッダー名は小文字とする。同じ名前の値は到着順に保ち、
異なる名前どうしの順序は規定しない。
応答 `std::io::http::response` は `status: int`、`headers: list (str, bytes)`、
`body: bytes` を持つ。2xx 以外も応答として返す。自動転送は行わない。

`get_with_limits url headers bounds` と `post_with_limits url headers body bounds`
は末尾に `std::io::http::limits` を取る。指定を省く呼び出しには次の既定値を用いる。

| フィールド | 型 | 既定値 | 対象 |
| --- | --- | --- | --- |
| `timeout_ms` | `int` | 30000 | 送受信全体のミリ秒数 |
| `body_bytes` | `int` | 8388608 | 送信本文と受信本文のそれぞれ |
| `header_bytes` | `int` | 65536 | 送信ヘッダーと受信ヘッダーのそれぞれ。先頭行と終端を含む |

通信の失敗、不正な要求、上限超過は `http_err::failed str` で捕捉できる。
`std::io::http::http::exchange` は POST なら真となる真偽値、URL、ヘッダー、本文
（GET では空）、上表の三つの整数を順に組で取り、`result response http_err` を返す。
通常のネイティブ実行に限り、利用者のハンドラが扱わなかった操作を実際に送る。
プレビューと未対応ホストからは送信しない。

### `std::io::process` の実行　〔確定、2026-12-24〕

`std::io::process::run program args` は実行ファイル名を `str`、引数列を
`list str` で受け取る。通常のネイティブ実行ではシェルを挟まずに子を起動し、
標準入力を閉じて終了を待つ。結果は `std::io::process::output` である。

| フィールド | 型 | 内容 |
| --- | --- | --- |
| `code` | `opt int` | 終了コードがあれば非ゼロでも `just`。シグナル終了は `nil` |
| `stdout` | `std::text::bytes::bytes` | 子の標準出力 |
| `stderr` | `std::text::bytes::bytes` | 子の標準エラー出力 |

起動や入出力の失敗は `process_err::failed str` で捕捉できる。操作
`std::io::process::process::exec` は引数の組を取り、結果を
`result output process_err` で返す。プレビューと未対応ホストでは子を起動しない。

出典は 2026-12-24 のユーザー決定（標準のプロセス起動、標準入出力と終了の契約）と
[§5 の操作と捕捉](05-effects.md)。[実行境界と核の範囲](../notes/design/2026-12-24-native-requests.md)を参照。

### `std::data::json`　〔確定、2026-12-24〕

[JSON](../lib/std/data/json.yu) は再帰する公開列挙型 `value` を使う。

```yuami
pub enum value = null | boolean bool | number str | string str
    | array (list value) | object (list (str,value))
```

- `parse : str -> result value str` は入力全体を一つの JSON 値として読み取る。
- `stringify : value -> result str str` は JSON のテキストを返す。
- 数は入力中の字面を保持する。例えば `-0`、`1.00`、`1e+0003` の綴りは変わらない。
  自分で作った `number` の文字列が JSON の数の文法に合わなければ書き出しに失敗する。
- 配列の要素、オブジェクトの名前と値の組は現れた順に保持する。同名の組も残る。
  文字列はエスケープを解いた値であり、表記や区切りの空白の保存は求めない。
- 失敗時は `result::err` に理由を入れる。

出典は 2026-12-24 のユーザー決定（再帰 enum、順序と重複、数値の字面、理由つきの
結果）と [RFC 8259 §§2–7](https://www.rfc-editor.org/rfc/rfc8259.html#section-2)。
[核と実装の範囲](../notes/design/2026-12-24-standard-text-codecs.md)を参照。

### `std::text::regex`　〔確定、2026-12-24〕

[正規表現](../lib/std/text/regex.yu)の引数はパターン、検索する文字列の順である。
Unicode 対応の Rust regex 構文を使い、入力の左から検索する。同じ場所から始まる
候補の優先順もパターンに従う。例えば `a|ab` は `ab` の先頭の `a` に一致する。
式が不正な場合は、どの関数も `result::err` に理由を入れる。

| 関数 | 型 | 成功時の値 |
| --- | --- | --- |
| `is_match` | `str -> str -> result bool str` | 一つでも一致があれば `true` |
| `find` | `str -> str -> result (opt str) str` | 最初の一致を `just` で包む。一致がなければ `nil` |
| `find_all` | `str -> str -> result (list str) str` | 重ならない一致を出現順に並べた列 |
| `captures` | `str -> str -> result (list (opt str)) str` | 最初の一致全体を 0 番とし、以後は捕捉番号順。不一致は空の列 |
| `split` | `str -> str -> result (list str) str` | 各一致の前後に残る断片の列。先頭、途中、末尾の空の断片も含む |
| `replace_all` | `str -> str -> str -> result str str` | 各一致を第 3 引数に置き換えた文字列。`$1` などもそのまま使う |

一致は書記素の途中で区切られることがある。空の式で `αβ` を検索すると
`find` は `ok(just "")`、`find_all` は空文字列三つを含む列を返す。
`captures` は参加しなかった組を `nil`、空文字列に一致した組を `just ""` で表す。
捕捉の番号と不一致時の値は 2026-12-26 のユーザー決定で確定した。

出典は 2026-12-24 のユーザー決定（Unicode、左優先、文字列での取得、分割、
リテラル置換、理由つき結果）と Rust regex の[検索と分割](https://docs.rs/regex/latest/regex/struct.Regex.html)、
[置換](https://docs.rs/regex/latest/regex/struct.NoExpand.html)。
[核と実装の範囲](../notes/design/2026-12-24-standard-text-codecs.md)を参照。

### `float` の数値関数　〔確定、2026-12-30〕

`float` の値で以下のメソッドを使える。取り込みは不要で、戻り値はいずれも
`float` である。`float::pi` は円周率を表す `float` の定数で、これも取り込みを要しない。

| 呼び出し | 値 |
| --- | --- |
| `x.sqrt` | 平方根。負の値には NaN を返す |
| `x.exp`、`x.ln` | 自然指数関数、自然対数 |
| `x.pow y` | `x` の `y` 乗 |
| `x.sin`、`x.cos`、`x.tan` | 正弦、余弦、正接 |
| `y.atan2 x` | `x` と `y` の符号から象限を決めた偏角 |
| `x.abs` | 絶対値 |
| `x.floor`、`x.ceil` | 負の無限大側、正の無限大側へ丸めた整数値 |
| `x.round` | 最近接の整数値。中間では偶数を選ぶ |

例えば `(2.5).round` は `2.0`、`(3.5).round` は `4.0`、`(-2.5).round` は `-2.0`。

`pow` の特殊値の扱いは同梱する `libm` に従う。例えば、−0 の 3 乗は −0、
−1 の +∞ 乗は 1、−∞ の 0.5 乗は +∞ である。

統計ライブラリの `root` と `ln` は従来どおり負の引数で異常終了する。

出典は 2026-12-30 のユーザー決定（公開するメソッド、定数名、負の平方根、
丸め方、戻り値の型、`pow` の特殊値、統計の境界処理）。[計算の核と検証の範囲](../notes/design/2026-12-30-float-methods.md)を参照。

## 確認してほしい点

なし（K1・K2 は反映済み）。
