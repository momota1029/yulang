# role

role は、型ごとに違う振る舞いに名前を付ける仕組みです。
Haskell の型クラスや Rust の trait に近いものです。
`role` で必要なメソッドを宣言し、`impl` で型ごとに実装します。

## 宣言と実装

```yulang
role Describe 'a:
    our a.describe: str

impl Describe int:
    our n.describe = "the number " + n.show

impl Describe bool:
    our b.describe = if b: "yes" else: "no"

say: 3.describe
say: true.describe
```

```text
the number 3
yes
```

- `role Describe 'a:` は、型 `'a` についての role `Describe` を宣言します。
- `our a.describe: str` は、`'a` の値 `a` に `.describe` というメソッドがあり、`str` を返すことを表します。
- `impl Describe int:` は、`int` についての実装です。中の `n` はメソッドを呼んだ値です。

自分で宣言した struct も `impl` の対象にできます。

```yulang
role Describe 'a:
    our a.describe: str

struct point { x: int, y: int }

impl Describe point:
    our p.describe = "(" + p.x.show + ", " + p.y.show + ")"

say: (point { x: 1, y: 2 }).describe
```

```text
(1, 2)
```

`struct` の `with:` の中に `impl` を書くこともできます。その struct が role の引数になるので、`impl Size:` のように型を省けます。

```yulang
role Size 'a:
    our a.size: int

struct bag { count: int } with:
    impl Size:
        our b.size = b.count

say: (bag { count: 3 }).size
```

```text
3
```

## role を使う関数

role のメソッドを使う関数を書くと、その関数の型に「この role を実装していること」という条件が付きます。

```yulang
role Describe 'a:
    our a.describe: str

impl Describe int:
    our n.describe = "the number " + n.show

impl Describe bool:
    our b.describe = if b: "yes" else: "no"

pub both x y = x.describe + " / " + y.describe

say: both 1 false
```

```text
the number 1 / no
```

`yulang check --types` で見ると、`both` には次の型が付いています。

```text
both: 'a -> 'b -> str where 'a: Describe, 'b: Describe
```

`x` と `y` は別々の型でよく、それぞれが `Describe` を実装していれば呼べます。
どの実装を使うかは、呼び出す場所で引数の型から決まります。

標準の演算子も role で定義されています。
たとえば `+` は `Add`、`for` で回せるものは `Fold` です。

```yulang
pub sum xs = xs.fold 0 (\acc x -> acc + x)

say: sum [1, 2, 3]
say: sum [1.5, 2.5]
```

```text
6
4.0
```

```text
sum: 'a -> ('b | int) where 'a: Fold(item = 'b), ('b | int): Add
```

`Fold(item = 'b)` は「要素の型が `'b` である `Fold`」という意味です。
`('b | int)` は、要素の型と初期値の `0` の型をまとめた型で、そこに足し算ができることを求めています。

引数にメソッドを呼ぶとき、その引数の型が何も決まっていないと、`.map` は role のメソッドではなく record の項目 `map` として扱われます。
list を受け取るつもりなら、引数に型を書きます。

```yulang
pub show_all (xs: list 'a) = xs.map (\x -> x.show)

say: show_all [1, 2, 3]
```

```text
[1, 2, 3]
```

```text
show_all: list 'a -> list str where 'a: Display
```

## derives

よく使う role は、`struct` の宣言に `derives` を付けると自動で実装されます。
`Eq` は `==` による比較、`Debug` は `.debug` による表示です。

```yulang
struct point { x: int, y: int } derives Eq, Debug

say: point { x: 1, y: 2 } == point { x: 1, y: 2 }
say: (point { x: 1, y: 2 }).debug
```

```text
true
point { x: 1, y: 2 }
```

## 引数を持つ role と関連型

role は二つ以上の型引数を持てます。また、`type` で**関連型**を宣言すると、実装ごとに決まる型を role の中で使えます。

`struct` の `with:` の中に `impl` を書くと、その struct が role の最初の引数になります。

```yulang
role Pick 'container 'key:
    type value
    our container.pick: 'key -> value

struct pair 'left 'right { left: 'left, right: 'right } with:
    impl Pick int:
        type value = 'left
        our p.pick _ = p.left

    impl Pick bool:
        type value = 'right
        our p.pick _ = p.right

my p = pair { left: 10, right: false }

say: (p.pick 0, p.pick true)
```

```text
(10, false)
```

- `role Pick 'container 'key:` は、入れ物の型と鍵の型の二つを引数に取ります。
- `type value` は関連型です。何が取り出されるかは実装ごとに決まります。
- `impl Pick int:` は `Pick (pair 'left 'right) int` の実装で、鍵が `int` なら `left` を取り出します。`impl Pick bool:` は鍵が `bool` のときで、`right` を取り出します。
- `p.pick 0` と `p.pick true` は、鍵の型によって別の実装が選ばれ、結果の型も `int` と `bool` に分かれます。

型引数を持つ型にも `impl` を書けます。型引数は `impl` の中で使えます。

```yulang
role Container 'c:
    type item
    our c.first: item

struct box 'a { value: 'a }

impl Container (box 'a):
    type item = 'a
    our b.first = b.value

say: (box { value: 7 }).first
say: (box { value: "seven" }).first
```

```text
7
seven
```

## 次に読むもの

- [はじめに](./)：概要と試し方
- [値と関数](./values)
- [エフェクト](./effects)
