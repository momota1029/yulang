# 標準ライブラリの探し方

標準ライブラリの名前は`std::`から始まる。
[宣言索引](./index.md)では、関数名のほか、`text/str.yu`のようなファイル名や`std::data::map`のような名前でも検索できる。

## よく使う関数と読み込み方

`say`や`each`はそのまま使える。
`std::text::str::split_once`のように長い名前を何度も使うなら、[`use`](./modules.md)で短く書ける。

```yuami
use std::text::str::split_once

say: split_once "key=red=blue" "="
say: split_once "abc" "="
```

```text
just ("key", "red=blue")
nil
```

関数名が重なる場合は、`use std::text::str::split_once as divide`のように別名を付ける。

| 目的 | 名前の例 | 解説 |
| --- | --- | --- |
| 先頭の値を安全に読む | `first`、`last` | [リスト](./collections.md) |
| キーで値を引く | `std::data::map::get` | [マップと集合](./collections.md) |
| 失敗する処理をつなぐ | `and_then`、`unwrap_or` | [結果とエラー](./errors.md) |
| 文字列を検索する | `std::text::regex::find` | [正規表現](./text.md) |
| JSONを読む | `std::data::json::parse` | [文字列とテキスト処理](./text.md) |
| 先頭から値を読み取る | `std::text::parse::read_prefix` | [パーサー](./parsers.md) |
| 条件を満たす答えを探す | `each`、`guard`、`once` | [探索](./effects.md) |
| データを集計する | `std::stats`、`std::bioc::matrix` | [配列、行列と統計](./numeric.md) |

## `std::text::config`で設定値を読む

`parse`は設定の文字列を受け取る。
`get`にセクション名とキーを渡すと、最後に登録された値が`just`に入り、見つからなければ`nil`になる。

```yuami
my cfg = std::text::config::parse "mode=dev\n[server]\nport=8000\nport=9000"
say: cfg.get "" "mode"
say: cfg.get "server" "port"
say: cfg.get "server" "name"
```

```text
just "dev"
just "9000"
nil
```

セクション見出しの前にあるキーには空文字列を指定する。
数字に見える設定値も文字列として返る。
整数への変換には[`to_int`](./errors.md)を使える。

## `std::io::file`でファイルを行ごとに処理する

`fold_lines`はパス、初期値、途中の値と1行を受け取る関数を順に取る。
ファイルの読み取りには、ファイルにアクセスできる実行環境が要る。

次の例はリポジトリのルートからCLIで実行し、[設定ファイル](https://github.com/momota1029/yuami/blob/main/examples/config-file-text/sample.conf)の空行以外の行数を数える。

```yuami
my path = std::text::path::of_bytes: std::text::str::to_bytes "examples/config-file-text/sample.conf"
say: std::io::file::fold_lines path 0: \count line ->
    if line.trim == "": count else: count + 1
```

```text
5
```

コメント行も数に含めている。
入力に改行があると、関数が受け取る行にも改行が残る。
文字列全体が必要な場合は`std::io::file::read_text path`を使う。
どちらも読み取りに失敗すると`io_err`が発生する。

## 用途別のソースと実例

ライブラリの宣言には、実行環境によって利用できる操作が異なるものもある。
次のリンク先では必要なファイルやビルド方法を調べられる。

| 用途 | ソース、実例 |
| --- | --- |
| コマンドライン引数、テスト | [`args::get`、`mod test`](./cli.md) |
| ファイル、ログの集計 | [`fold_lines`でログを集計する例](https://github.com/momota1029/yuami/blob/main/examples/config-file-text/log_stats.yu) |
| HTTP、時刻、タスク | [`std::io::http`](https://github.com/momota1029/yuami/blob/main/lib/std/io/http.yu)、[`std::time`](https://github.com/momota1029/yuami/blob/main/lib/std/time.yu)、[`std::control::task`](https://github.com/momota1029/yuami/blob/main/lib/std/control/task.yu) |
| 統計、欠損値、主成分分析 | [統計の関数一覧](https://github.com/momota1029/yuami/blob/main/examples/stats/README.md)、[注釈付きの行列](https://github.com/momota1029/yuami/blob/main/examples/bioc/README.md) |
| Yumarkで組版、PDF、作図 | [原稿からPDFへ](./documents.md)、[論文の原稿](https://github.com/momota1029/yuami/blob/main/examples/yumark_article/main.yu)、[作図](https://github.com/momota1029/yuami/blob/main/examples/yumark_graphics/README.md)、[統計図](https://github.com/momota1029/yuami/blob/main/examples/yumark_statistics/README.md) |
| ゲーム、入力、物理 | [ゲームの描画と入力](./games.md)、[ウィンドウの実例](https://github.com/momota1029/yuami/blob/main/examples/window/README.md) |
| 音楽、WAV、試聴 | [譜面と演奏](./music.md)、[演奏の作例](https://github.com/momota1029/yuami/blob/main/examples/yumark_movie/band.yu) |
| 動画、MP4 | [場面と尺](./video.md)、[Yumarkの動画](https://github.com/momota1029/yuami/blob/main/examples/yumark_movie/README.md) |

## 宣言索引の読み方

検索結果の`pub`で始まる行は、[`lib/std`](https://github.com/momota1029/yuami/tree/main/lib/std)にある宣言の先頭の抜粋である。
`pub xs.map f`なら、受け手が`xs`、メソッド名が`map`、引数が`f`になる。
宣言に[文書コメント](./syntax.md)が付いていれば、その下に原文を表示する。
公開関数を参照したときの型を処理系が表示できる場合は、宣言の下にその型も載せる。
例えば`list 'a -> opt 'a`で検索すると、`first`と`last`が見つかる。
型は表示された文字列で検索する。特定の呼び出しで得られる型は[`check --types`](./cli.md)で調べる。

索引は各ファイル直下の`pub`宣言と、その直下の`pub`で始まるメソッドや操作を対象とする。
`pub use`による再公開、`impl`内の実装、個々の項目や列挙型の構成子、処理系の組み込み関数は対象外である。
ファイル名は定義元を示す。
実際に呼び出すときは、項目ごとの例にある`use`やメソッドの書き方を参照する。
