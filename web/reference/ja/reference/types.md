# 型とパターンマッチ

型注釈で受け取れる値を決め、`my`で値を分解したり、`case`で形ごとに処理を選んだりする。

## `:`と`as`で型を指定する

名前、引数、戻り値の型は`:`の後ろに書く。
式の途中で型を指定するときは`as`を使う。
式の中の`:`には[関数を呼び出す](./functions.md)役割がある。

```yuami
my count: int = 3
my double(n: int): int = 2 * n
my empty = [] as list int
say: double count
say empty
```

```text
6
[]
```

| 型 | 値の例 | 用途 |
| --- | --- | --- |
| `int` | `42` | 任意精度の整数 |
| `rat` | `1 / 2` | 正確な有理数 |
| `float` | `0.5` | 倍精度浮動小数点数 |
| `bool` | `true`、`false` | 条件式 |
| `str` | `"青"` | 文字列 |
| `()` | `()` | 空の組 |
| `list int` | `[2, 3]` | 整数を並べた値 |
| `opt int` | `just 3`、`nil` | 整数の有無 |
| `result int str` | `ok 3`、`err "空"` | 成功時の整数と失敗時の文字列 |

## `'a`と`->`で関数の型を読む

`'a`のように書く**型変数**は、注釈の中で直接使える。
`'a -> 'a`は入力と出力に同じ型を使う関数の型である。
`_`はその位置の型を推論に任せる。

```yuami
my keep(x: 'a): 'a = x
say: keep 7
say: keep "青"
```

```text
7
青
```

`int -> int -> int`は`int -> (int -> int)`と読む。
整数を一つ渡すと、次の整数を受け取る関数が返る。
`(int, int) -> int`が受け取るのは、二つの整数をまとめた組一つである。
矢印の右に`[console]`のような記載がある場合は[エフェクト行](./effects.md)を参照。

## `:t`で調べた型の括弧、`['e]`、`where`を読む

関数を引数に取るときは、括弧の内側の矢印をひとまとまりとして読む。
たとえば`(int -> int) -> int -> int`の最初の引数は整数を受け取って整数を返す関数である。
その関数を渡すと`int -> int`が残る。

次の`twice`は引数の関数を2回使う。
[`\.add(1)`](./functions.md)を渡すと、整数に2を足す関数が得られる。

```yuami
my twice(f: int -> int, x: int) = f (f x)
my plus_two = twice (\.add(1))
say: plus_two 3
```

```text
5
```

[REPL](./cli.md)で`:t`（`:type`の短縮形）を使うと、型の中にエフェクトや制約も現れる。

```text
yu> my twice(f: int -> int, x: int) = f (f x)
yu> :t twice
(int ['e] -> ['e] int) -> int -> ['e] int
yu> :t twice (\.add(1))
int -> int
yu> :t say
'a -> [out] () where 'a: Display
```

| 表示 | 読み方 |
| --- | --- |
| `(int ['e] -> ['e] int)` | `twice`に渡す関数の型。`'e`は[エフェクト行](./effects.md)を表す変数である。 |
| `-> int -> ['e] int` | 次の整数を渡すと、その関数が使うエフェクトを伴って整数を返す。`\.add(1)`の場合、残る行は空なので表示から省かれる。 |
| `'a -> [out] ()` | `say`は型`'a`の値を一つ受け取り、出力を行って`()`を返す。 |
| `where 'a: Display` | 引数の型`'a`には[`Display`の実装](./roles.md)が必要になる。 |

## `my`で組と`record`を分解する

組（`tuple`）は位置で、`record`は項目名で値を取り出す。
組の位置は`.0`から始まる。
`my`の左辺には、入力に必ず合う形だけを書ける。

```yuami
my pair = (3, 4)
my (x, y) = pair
my point = { x, y }
my { x: left, y: top } = point
say pair.0
say: left + top
```

```text
3
7
```

一つの要素を持つ組は`(3,)`、一つの項目を持つ`record`は`{x: 3,}`と書く。
末尾のコンマを省くと、`(3)`の値は整数の3になり、`{x: 3}`は内部で`x`に3を渡す呼び出しになる。

## `..`で`record`の項目を補う

`{x: 3, ..base}`は`base`の項目を取り込み、同名の項目には先に書いた値を使う。
`{x: int}`を要求する関数には、`x`以外の項目があっても渡せる。

```yuami
my base = { x: 1, y: 2 }
my get_x(p: {x: int}) = p.x
say: get_x { x: 3, ..base }
say: get_x { ..base, x: 3 }
```

```text
3
1
```

`..base`を先に書いた場合、`x: 3`が使われるのは`base`に`x`がないときだけである。
一つの`record`式に直接書ける`..`は1個までである。

## `struct`で型に名前を付ける

`struct`は名前で区別する型を作る。
値を作るときは型名の後に項目を並べ、既定値のない項目をすべて指定する。
`type 名前 = 型`は既存の型に別名を付ける。

```yuami
type pixels = int
struct size { width: pixels, height: pixels }
my area(s: size) = s.width * s.height
my icon = size { width: 16, height: 24 }
say: area icon
```

```text
384
```

`pixels`には整数をそのまま渡せる。
`area`の引数には、`width`と`height`を持つ`size`の値を渡す。

## `enum`と`case`で値の形ごとに分岐する

`enum`は複数の形を持つ型を作る。
`case`は上から順に照合し、最初に形と条件が合った分岐の値を返す。
入力のすべての形を覆わないと型検査でエラーになる。

```yuami
enum stock = sold_out | left int

my describe s = case s:
    stock::sold_out -> "売り切れ"
    stock::left n if n < 3 -> "残りわずか"
    stock::left _ -> "在庫あり"

say: describe stock::sold_out
say: describe: stock::left 2
say: describe: stock::left 8
```

```text
売り切れ
残りわずか
在庫あり
```

`if`付きの分岐は網羅性の検査に数えない。
`_`は値に名前を付けずに受け取る。
`sold_out`を[`use`](./modules.md)で取り込まずに単独で書くと、どの値にも合う新しい名前になる。
特定の形に合わせるには`stock::sold_out`と書く。

`case`では[`list`](./collections.md)の長さでも分岐できる。
`[x, ..rest]`は先頭を`x`、残りの要素を`rest`として取り出す。

```yuami
my tail xs = case xs:
    [] -> []
    [_, ..rest] -> rest

say: tail [3, 5, 8]
say: tail [3]
```

```text
[5, 8]
[]
```

`[]`と`[x]`だけでは長さが2以上の場合を覆えない。
先頭だけが必要なら`[x, ..]`と書く。
