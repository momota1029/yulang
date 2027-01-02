# コマンドライン

`yuami run`でプログラムを実行し、`yuami check`で型を調べ、`yuami test`でテストを実行する。
コマンド例は`yuami`をインストールした環境で、ファイルを保存したディレクトリから実行する。
引用符や`printf`の使い方は`sh`に従う。

## `run`でファイルや短い式を実行する

`yuami run main.yu`は`main.yu`を実行する。
`run`を省いた`yuami main.yu`も同じ動作をする。
次の例を`main.yu`に保存して実行すると、`say`が計算結果を1行出力する。

```yuami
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
yuami run -e 'say: 40 + 2'
printf '%s\n' 'say: 40 + 2' | yuami run -
```

## PDFの組版、ゲームの起動、WAVとMP4の出力

原稿を処理する関数と、実行するコマンドを組み合わせる。
たとえば、`write_article`で組版した原稿は、出力先の拡張子を`.mp4`にしても動画にはならない。

| 目的 | コマンドの例 | 関数と実行環境 |
| --- | --- | --- |
| 論文を組版する | `yuami run -o paper.pdf paper.yu` | [`write_article`とフォント](./documents.md) |
| 窓を開く | `yuami run game.yu` | [`game`と`window`機能](./games.md) |
| 演奏を書き出す | `yuami wav song.yu -o song.wav` | [`write_audio`と`conduct`](./music.md) |
| 編集しながら聴く | `yuami play song.yu --watch` | [`playback`機能](./music.md) |
| 動画にする | `yuami movie film.yu -o film.mp4` | [`write_movie`と動画用ツール](./video.md) |

## `repl`で式を試し、`:type`で型を調べる

端末で`yuami repl`を実行すると、対話モード（REPL）が始まる。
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
実行環境はPlaygroundと同じなので、[ファイルを読む例](./library.md)は`yuami run`で試す。

## REPLで`my f n =`や`say:`の後に改行してブロックを書く

端末やPlaygroundのREPLで`my f n =`や`say:`の後にEnterを押すと、入力待ちの印が`...`に変わる。
次の行は自動で一段（空白4個）深くなる。
本文の途中でEnterを押すと字下げが続く。
空行でEnterを押すと、ブロック全体を実行する。

次の例で`...`だけの行では、字下げを残したままEnterを押す。
最初の空行で`f`を定義し、次の空行で`say`を実行する。

```text
yu> my f n =
...     my m = n + 1
...     m * 2
...
yu> say:
...     f 20
...
42
```

`else:`を`if`と同じ深さに戻すときは、余分な空白を消してから入力する。
途中で書くのをやめるには、続きの行に`:cancel`と入力する。
複数の定義の間に空行を挟みたいときは、`:{`で始めて`:}`で終える。

## PlaygroundのREPLでエディタの定義を使う

[Playground](https://yuami.momota.pw/)のエディタに`my double n = n * 2`と書き、出力欄で「REPL」を選ぶ。
次の2通りの[呼び出し](./functions.md)を試すと、`:`の有無で何を2倍にするかが変わる。

```text
yu> double 4 + 3
11
yu> double: 4 + 3
14
yu> :t double 4
int
```

Shift+Enterは送信せずに改行する。
入力欄の先頭行で↑を押すと前の入力を呼び出せる。
入力中のブロックはEscで取り消せる。

エディタのコードにエラーがあっても、REPLは空の状態から始まり、`1`のような式を試せる。
REPLで追加した定義は次の入力にも使える。
エディタを編集するか、別の例に切り替えるか、`:reset`を使うと、REPLで追加した定義は消える。

## `--print-roots`で式の値を見る

通常の`run`では式の値を計算しても、自動では表示しない。
`--print-roots`を付けると、プログラムが出力した内容に続けて、最上位の式の結果を表示する。

```sh
yuami run --print-roots -e '40 + 2'
```

```text
run roots [42]
```

`say: 40 + 2`に替えると、`42`を出力した後に`run roots [()]`が続く。
`say`自身の戻り値は`()`である。

## `check --types`と`--types-full`で公開型を調べる

`yuami check main.yu`はプログラムを実行せずに検査する。
型を表示するには、ファイル名の前に`--types`を置く。
`main.yu`に`our label = "hello"`と`pub twice(n: int) = n + n`を書いた場合、次の2行が出力される。

```sh
yuami check --types main.yu
```

```text
label: str
twice: int -> int
```

[`our`と`pub`](./modules.md)の名前が並び、`my`で定義した`base`は表示されない。
`twice`の[型](./types.md)は、整数を受け取って整数を返す関数を表す。
長い型の途中に`...`が入ったら、次のコマンドで省略前の型を読める。

```sh
yuami check --types-full main.yu
```

## `yuami doc`で説明と推論した型をまとめる

`main.yu`に次のコードを保存する。
`--`から始まる1行は`first`の[文書コメント](./syntax.md)になる。
`ends`の説明は`---`で囲んで、複数の段落をYumarkで書く。

```yuami-fragment
-- 先頭の要素を just で包んで返す。空のリストなら nil を返す。
pub first = std::data::list::first

---
リストの**先頭と末尾**を対にして返す。

要素が1個なら、両方に同じ値が入る。
---
pub ends xs = (first xs, std::data::list::last xs)
```

<a href="/ja/reference/examples/main.yu" download="main.yu">main.yuを保存</a> ·
<a href="/ja/reference/examples/api.html" target="_blank" rel="noopener">生成したAPIリファレンスを開く</a>

```sh
yuami doc main.yu
yuami doc --json main.yu
yuami doc --std -o doc/std.html
```

最初のコマンドで`doc/index.html`を作る。
ブラウザで開くと、宣言、推論した型、説明が並ぶ。
`first`の型は`list 'a -> opt 'a`、`ends`の型は`list 'a -> (opt 'a, opt 'a)`になる。
型を検索欄に貼ると、その型を含む宣言が残る。
`--open`を付けると生成後にファイルを開く。

ファイル名を省くと`main.yu`を読む。
通常は`pub`の宣言を収録し、`--private`を付けると`our`と`my`も含める。
対象のプログラムやコメント内のコマンドは実行しない。
PDF出力に対応した処理系では`yuami doc --pdf`で`doc/index.pdf`を作れる。

2番目のコマンドは宣言の配列をJSONで標準出力に書く。
表示できる型がある項目には`type`が付く。
3番目のコマンドは処理系に同梱された[標準ライブラリ](./library.md)の索引を作る。

## `--`の後にスクリプトの引数を渡す

`yuami run ファイル名 -- 引数`の形で渡した引数を、`args::get()`は書いた順に`list str`として返す。
次の例を`args.yu`に保存する。
引数なしで実行すると空の`list`を返す。

```yuami
say: args::get()
```

```text
[]
```

空白を含む文字列を一つの引数にするには、端末で引用符を付ける。
`--`より後の`--verbose`も、そのままスクリプトに届く。

```sh
yuami run args.yu -- "red apple" --verbose
```

```text
[red apple, --verbose]
```

## `mod test`に書いたテストを実行する

`mod test 名前:`の中では、値の定義がそれぞれ1件のテストになる。
左辺に引数を持つ関数は補助関数として扱う。
`期待値 assert_eq 式`は式の結果と期待値を比較する。

次の例を`prices.yu`に保存する。
`yuami run prices.yu`はテストを飛ばし、`price 3`の結果を出力する。

```yuami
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

`yuami test prices.yu`が実行するのは`empty`と`pair`の2件である。

```sh
yuami test prices.yu
```

```text
test result: 2 passed; 0 failed
```

`pair`の期待値を200に替えると、標準エラー出力に`FAIL prices::pair`と`200 != 240`が現れる。
失敗があっても残りのテストは続く。
失敗したテストがあると、コマンドの終了コードは1になる。

## 診断から原因を絞る

実行時に型エラーが出たら、まず同じファイルに`yuami check`を使う。
出力やファイルの書き込みを繰り返さずに、診断が指す場所を調べられる。

| 表示や症状 | 調べる箇所 |
| --- | --- |
| `usage: yuami` | `run`の入力をファイル、標準入力、`-e`のいずれか一つに絞る。スクリプトの引数の前に`--`を置く。 |
| `Unknown("twice")` | `twice`の綴りと、[`use`で取り込んだ名前](./modules.md)を確認する。 |
| `NonExhaustiveCase` | [`case`の分岐](./types.md)のうち、`if`のないものだけで入力のすべての形を覆えるか調べる。 |
| `ModuleLoad(Conflict(...))` | [子モジュールの探索先](./modules.md)に同じ名前の候補が複数ないか調べる。 |
| `check`に成功してもテストが失敗する | `check`は`mod test`を飛ばす。`test`で失敗した名前と期待値を確認する。 |
