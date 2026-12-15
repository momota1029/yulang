# 値と関数

このページでは、数や文字列、list・tuple・record、関数、パターン、struct、可変な束縛を順に見ていきます。
例はすべて `yulang run` で実行し、下に出力を載せています。

## 数と文字列

整数どうしの割り算は、割り切れなければ有理数になります。
浮動小数と整数を混ぜると浮動小数になります。

```yulang
say: 7 / 2
say: 7.0 / 2.0
say: 1 + 2.5
```

```text
7/2
3.5
3.5
```

文字列の中の `%{...}` には、式の値を埋め込めます。
`.show` は値を表示用の文字列にし、`.len` は文字数を返します。

```yulang
my name = "Yulang"
say "hello, %{name}"
say: "length: " + name.len.show
```

```text
hello, Yulang
length: 6
```

文字列は Unicode のコードポイント順で大小を比べます。

```yulang
say: "apple" < "banana"
say: "b" < "a"
```

```text
true
false
```

## list・tuple・record

list は `[...]`、tuple は `(...)`、record は `{ 名前: 値 }` で書きます。

```yulang
my xs = [1, 2, 3]
say: xs.map (\x -> x * 10)
say: xs.fold 0 (\acc x -> acc + x)

my pair = (1, "one")
my (n, word) = pair
say n
say word

my person = { name: "Ada", age: 36 }
say person
say: person.name
my { name, age } = person
say: age + 1
```

```text
[10, 20, 30]
6
1
one
{age: 36, name: "Ada"}
Ada
37
```

`(n, word)` や `{ name, age }` のように、束縛の左辺にはパターンを書けます。
`\x -> x * 10` は無名関数です。
record は項目を名前順に並べて表示します。

## 関数

`my` の左辺に引数を並べると関数になります。引数を一部だけ渡すと、残りを待つ関数になります。

```yulang
my add x y = x + y
my add1 = add 1
say: add1 41

my fact n = if n == 0: 1 else: n * fact (n - 1)
say: fact 10
```

```text
42
3628800
```

引数に record のパターンを書き、各項目に既定値を付けると、名前付きの省略できる引数になります。
既定値は左から順に評価され、後の項目は前の項目を参照できます。

```yulang
my area {width = 1, height = 2} = width * height
say: area { width: 3 }
say: area {}
say: area { width: 3, height: 4 }

my f {a = 1, b = a + 1, c = b + 1} = (a, b, c)
say: f {}
say: f { a: 10 }
```

```text
6
2
12
(1, 2, 3)
(10, 11, 12)
```

## case とパターン

`case` は値をパターンに順に照らし、最初に合った腕を選びます。
`if` を付けた腕は、条件が真のときだけ選ばれます。

```yulang
my sign n = case n:
    0 -> "zero"
    n if n > 0 -> "positive"
    _ -> "negative"

say: sign 5
say: sign 0
say: sign -3
```

```text
positive
zero
negative
```

`:ok` のようにコロンで始まる名前は、宣言なしで使えるタグです。
タグに値を付けて渡し、`case` で取り出せます。

```yulang
my render status = case status:
    :ok msg -> "[ok] " + msg
    :err code -> "[err " + code.show + "]"
    :pending -> "..."

say: [render(:ok "hello"), render(:err 404), render :pending]
```

```text
[[ok] hello, [err 404], ...]
```

値があるかもしれないときは `opt` を使います。`opt::just` が値のある場合、`opt::nil` がない場合です。

```yulang
my next x = case x:
    opt::just v -> v + 1
    opt::nil -> 0

say: next (opt::just 3)
say: next opt::nil
```

```text
4
0
```

list のパターンは長さで照合します。`[x, ..]` は要素が 1 個以上の list に当てはまり、先頭を `x` に束縛します。
`[]` と `[x]` だけでは長さ 2 以上が残るので、最後に `[x, ..]` か `_` を置きます。

```yulang
my describe xs = case xs:
    [] -> "empty"
    [x] -> "one: " + x.show
    [x, ..] -> "starts with " + x.show

say: describe []
say: describe [7]
say: describe [1, 2, 3]
```

```text
empty
one: 7
starts with 1
```

## enum

`enum` は、いくつかの variant のどれか一つを値とする型を宣言します。
variant は複数の値や record を持てます。

```yulang
enum shape:
    circle { r: float }
    rect float float

my area s = case s:
    shape::circle { r } -> 3.0 * r * r
    shape::rect w h -> w * h

say: area (shape::circle { r: 1.0 })
say: area (shape::rect 2.0 3.5)
```

```text
3.0
7.0
```

## struct とメソッド

`struct` は名前の付いた record 型を宣言します。
`with:` の中に `our` でメソッドを書くと、その型の値に `.` で呼べるようになります。
`p` はメソッドを呼んだ値を表します。

```yulang
struct point { x: int, y: int } with:
    our p.norm2 = p.x * p.x + p.y * p.y

say: point { x: 3, y: 4 } .norm2
```

```text
25
```

field には list も置けます。list の型は `list int` のように書きます。

```yulang
struct bag { name: str, items: list int } with:
    our b.total = b.items.fold 0 (\acc x -> acc + x)

my b = bag { name: "coins", items: [1, 5, 10] }
say: b.name + ": " + b.total.show
```

```text
coins: 16
```

`derives` を付けると、比較（`Eq`）や表示（`Debug`）が自動で用意されます。

```yulang
struct point { x: int, y: int } derives Eq, Debug

say: point { x: 1, y: 2 } == point { x: 1, y: 2 }
say: point { x: 1, y: 2 } == point { x: 1, y: 3 }
say: (point { x: 1, y: 2 }).debug
```

```text
true
false
point { x: 1, y: 2 }
```

## 可変な束縛

束縛は普段は書き換えられません。書き換えたい名前には `$` を付けて宣言します。
`$x` で読み、`&x = 値` で書きます。

```yulang
my $total = 0
for x in [1, 2, 3, 4]:
    &total = $total + x
say $total
```

```text
10
```

list の要素も、同じ書き方で書き換えられます。

```yulang
my $xs = [2, 3, 4]
&xs[1] = 6
say $xs
```

```text
[2, 6, 4]
```

record や struct の項目も同じです。

```yulang
struct point { x: int, y: int } derives Debug

my $p = point { x: 1, y: 2 }
&p.x = 5
say: $p.debug
```

```text
point { x: 5, y: 2 }
```

可変な束縛は、内部では `var` というエフェクトとして扱われます。
書き換えは型からも見え、宣言したスコープの外で可変な変数として使うことはできません。詳しくは [エフェクト](./effects) で触れます。

## ループと早期 return

`for x in 範囲:` で順に回します。`0..` は 0 から始まる終わりのない範囲です。
`sub:` で囲んだブロックの中では、`return` でそのブロックから値を返して抜けられます。

```yulang
my first_square_over limit = sub:
    for x in 0..:
        if x * x > limit: return x
    0

say: first_square_over 50
```

```text
8
```

`return` も特別な構文ではなく、`sub` というエフェクトの操作の一つです。

## 次に読むもの

- [エフェクト](./effects)：`act` で操作を宣言し、`catch` で受け取る
- [role](./roles)：型ごとの振る舞いを宣言して実装する
