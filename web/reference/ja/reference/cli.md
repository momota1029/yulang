# コマンドライン

`yulang run`でプログラムを実行し、`yulang check`で型を調べ、`yulang test`でテストを実行する。
コマンド例は`yulang`をインストールした環境で、ファイルを保存したディレクトリから実行する。
引用符や`printf`の使い方は`sh`に従う。

## `run`でファイルや短い式を実行する

`yulang run main.yu`は`main.yu`を実行する。
`run`を省いた`yulang main.yu`も同じ動作をする。
次の例を`main.yu`に保存して実行すると、`say`が計算結果を1行出力する。

```yulang
my base = 3
our label = "hello"
pub twice(n: int) = n + n
say: twice base
```

```text
6
```

ファイルを作らずに試すには、`-e`の後にソースを一つの引数として渡す。
標準入力から読むときはファイル名の位置に`-`を書く。
次の二つのコマンドはどちらも`42`を出力する。

```sh
yulang run -e 'say: 40 + 2'
printf '%s\n' 'say: 40 + 2' | yulang run -
```

## PDFの組版、ゲームの起動、WAVとMP4の出力

原稿を処理する関数と、実行するコマンドを組み合わせる。
たとえば、`write_article`で組版した原稿は、出力先の拡張子を`.mp4`にしても動画にはならない。

| 目的 | コマンドの例 | 関数と実行環境 |
| --- | --- | --- |
| 論文を組版する | `yulang run -o paper.pdf paper.yu` | [`write_article`とフォント](./documents.md) |
| 窓を開く | `yulang run game.yu` | [`game`と`window`機能](./games.md) |
| 演奏を書き出す | `yulang wav song.yu -o song.wav` | [`write_audio`と`conduct`](./music.md) |
| 編集しながら聴く | `yulang play song.yu --watch` | [`playback`機能](./music.md) |
| 動画にする | `yulang movie film.yu -o film.mp4` | [`write_movie`と動画用ツール](./video.md) |

## `repl`で式を試し、`:type`で型を調べる

端末で`yulang repl`を実行すると、対話モード（REPL）が始まる。
`yu>`は入力を待つ印なので、その後ろだけを入力する。

```text
yu> my total n = n * 10
yu> total 12
120
yu> :type total 12
int
yu> :quit
```

前の行で定義した`total`を、続く行でも使える。
`:type`は式を実行せずに型を表示する。

| 入力 | 動作 |
| --- | --- |
| `:{`と`:}` | それぞれを単独の行に書き、間の複数行をまとめて入力する。 |
| `:cancel` | 入力中のブロックを取り消す。 |
| `:reset` | それまでに入力した定義と出力の記録を消す。 |
| `:help`、`:quit` | コマンド一覧を表示する、対話を終える。 |

このプレビュー版では、入力のたびに前の定義も含めて先頭から実行し直し、新しい出力だけを表示する。
エラーになった入力は残らない。
実行環境はPlaygroundと同じなので、[ファイルを読む例](./library.md)は`yulang run`で試す。

## `--print-roots`で式の値を見る

通常の`run`では式の値を計算しても、自動では表示しない。
`--print-roots`を付けると、プログラムが出力した内容に続けて、最上位の式の結果を表示する。

```sh
yulang run --print-roots -e '40 + 2'
```

```text
run roots [42]
```

`say: 40 + 2`に替えると、`42`を出力した後に`run roots [()]`が続く。
`say`自身の戻り値は`()`である。

## `check --types`と`--types-full`で公開型を調べる

`yulang check main.yu`はプログラムを実行せずに検査する。
型を表示するには、ファイル名の前に`--types`を置く。
`main.yu`に`our label = "hello"`と`pub twice(n: int) = n + n`を書いた場合、次の2行が出力される。

```sh
yulang check --types main.yu
```

```text
label: str
twice: int -> int
```

[`our`と`pub`](./modules.md)の名前が並び、`my`で定義した`base`は表示されない。
`twice`の[型](./types.md)は、整数を受け取って整数を返す関数を表す。
長い型の途中に`...`が入ったら、次のコマンドで省略前の型を読める。

```sh
yulang check --types-full main.yu
```

## `--`の後にスクリプトの引数を渡す

`yulang run ファイル名 -- 引数`の形で渡した引数を、`args::get()`は書いた順に`list str`として返す。
次の例を`args.yu`に保存する。
引数なしで実行すると空の`list`を返す。

```yulang
say: args::get()
```

```text
[]
```

空白を含む文字列を一つの引数にするには、端末で引用符を付ける。
`--`より後の`--verbose`も、そのままスクリプトに届く。

```sh
yulang run args.yu -- "red apple" --verbose
```

```text
[red apple, --verbose]
```

## `mod test`に書いたテストを実行する

`mod test 名前:`の中では、値の定義がそれぞれ1件のテストになる。
左辺に引数を持つ関数は補助関数として扱う。
`期待値 assert_eq 式`は式の結果と期待値を比較する。

次の例を`prices.yu`に保存する。
`yulang run prices.yu`はテストを飛ばし、`price 3`の結果を出力する。

```yulang
my price count = count * 120
say: price 3

mod test prices:
    my cost n = price n
    my empty = 0 assert_eq cost 0
    my pair = 240 assert_eq cost 2
```

```text
360
```

`yulang test prices.yu`が実行するのは`empty`と`pair`の2件である。

```sh
yulang test prices.yu
```

```text
test result: 2 passed; 0 failed
```

`pair`の期待値を200に替えると、標準エラー出力に`FAIL prices::pair`と`200 != 240`が現れる。
失敗があっても残りのテストは続く。
失敗したテストがあると、コマンドの終了コードは1になる。

## 診断から原因を絞る

実行時に型エラーが出たら、まず同じファイルに`yulang check`を使う。
出力やファイルの書き込みを繰り返さずに、診断が指す場所を調べられる。

| 表示や症状 | 調べる箇所 |
| --- | --- |
| `usage: yulang` | `run`の入力をファイル、標準入力、`-e`のいずれか一つに絞る。スクリプトの引数の前に`--`を置く。 |
| `Unknown("twice")` | `twice`の綴りと、[`use`で取り込んだ名前](./modules.md)を確認する。 |
| `NonExhaustiveCase` | [`case`の分岐](./types.md)のうち、`if`のないものだけで入力のすべての形を覆えるか調べる。 |
| `ModuleLoad(Conflict(...))` | [子モジュールの探索先](./modules.md)に同じ名前の候補が複数ないか調べる。 |
| `check`に成功してもテストが失敗する | `check`は`mod test`を飛ばす。`test`で失敗した名前と期待値を確認する。 |
