# 関数と呼び出し

関数は引数を一つずつ受け取る。
複数の引数を並べるほか、式全体を一つの引数として渡すこともできる。

## `my`で値と関数に名前を付ける

`my x = 式`は式の値を`x`と名付ける。
`my f x = 式`は`x`を受け取る関数`f`を定義する。
引数のある定義では、右辺からその関数自身を呼べる。

```yulang
my price = 120
my cost count = price * count
say: cost 3
```

```text
360
```

この後に`my price = price + 10`と書くと、右辺はそれまでの`price`を読む。
新しい`price`の値は130になる。
値を更新する場合は[可変な参照](./control.md)、名前を公開する場合は[`our`と`pub`](./modules.md)を使う。

## `f x y`と`f(x, y)`で引数を渡す

`f x y`は`f`に`x`を渡し、その結果に`y`を渡す。
通常の位置引数なら`f(x, y)`とも書ける。
`(`の前に空白を置いた`f (x, y)`は、組`(x, y)`を一つ渡す。

```yulang
my add x y = x + y
my total (x, y) = x + y
say: add 2 3
say: add(2, 3)
say: total (2, 3)
```

```text
5
5
5
```

`add`と`total`は[引数の型](./types.md)が異なる。
`f()`は`()`を一つ渡す呼び出しで、`f`だけなら関数そのものを指す。

## `:`で最後の引数をまとめる

`f: x + y`は和を`f`に渡す。
`f x + y`では、`f x`を求めた後に`y`を足す。
`:`の直後で改行して一段深く字下げすると、複数の文をまとめられる。
最後の式がそのまとまりの値になる。

```yulang
my double n = n * 2
say: double 3 + 4
say: double: 3 + 4
say: double:
    my count = 3
    count + 4
```

```text
10
14
14
```

## ラムダと部分適用で関数を渡す

`\x -> 式`は名前を付けずに書ける関数（**ラムダ**）である。
複数の引数を取る関数に先頭の引数だけを渡すと、残りを受け取る関数が得られる。
これを**部分適用**という。

```yulang
my twice f x = f:f x
my add x y = x + y
my add3 = add 3
say: twice add3 10
say: twice (\n -> n * 2) 10
```

```text
16
40
```

`twice`は受け取った関数を2回使う。
`add3`なら3を2回足し、ラムダなら2倍した結果をさらに2倍する。

## `|`で式をつなぐ（パイプライン）

`x | f`は`f x`と同じ意味を持つ。
右辺に引数があれば、左辺を最後の引数として渡す。
`20 | subtract 3`は`subtract 3 20`になる。

```yulang
my subtract amount x = x - amount
my double x = x * 2
20 | subtract 3 | double | say
```

```text
34
```

`==`は`|`より強く結び付く。
処理後の値を比べるには`(20 | subtract 3) == 17`と書く。
ほかの記号との関係は[演算子](./operators.md)を参照。

## `f(name = value)`で名前付き引数を指定する

`f(...)`で指定した名前付き引数は、一つの[`record`](./types.md)にまとめて位置引数の前に渡す。
関数側で`{rate = 2}`と書くと、`rate`がない場合に2を使う。

```yulang
my scale {rate = 2} x = rate * x
my triple = scale(rate = 3)
say: scale(5)
say: scale(5, rate = 4)
say: triple 5
```

```text
10
20
15
```

`scale`の最初の引数は、すべての項目を省略できる`record`である。
`scale(5)`では最初の位置引数が整数なので、先頭に`{}`を補う。
空白で引数を並べる場合や`|`ではこの補完がない。
既定値を使うには`scale {} 5`や`5 | scale {}`と書く。
