# エフェクトと探索

**エフェクト**（effect）は、計算の途中で外側に要求する操作を表す。
候補を選ぶ`each`や出力する`say`も、何を要求するかと、その要求をどう処理するかを分けて読める。

## `each`と`guard`で候補を絞る

`each xs`は`xs`から要素を一つ選ぶ。
`guard: 条件`は条件が偽ならその分岐を打ち切る。
計算の後ろに`.list`を付けると、残った各分岐の値をリストに集める。

```yulang
say: {
    my x = each [1, 2, 3]
    my y = each [1, 2, 3]
    guard: x < y
    (x, y)
}.list
```

```text
[(1, 2), (1, 3), (2, 3)]
```

候補の重複は残る。
条件を満たす組がなければ`[]`になる。
リストの要素を一度ずつ処理するだけなら[`for`](./control.md)を使える。

## `.once`で最初に見つけた答えを取る

`.once`は答えを一つ見つけた時点で探索を止め、[`opt`](./errors.md)で返す。
答えがないまま探索が終われば`nil`になる。

```yulang
my above xs = {
    my n = each xs
    guard: n > 5
    n
}.once

say: above 1..
say: above [1, 2]
```

```text
just 6
nil
```

終点のない`1..`では、条件を満たす値が見つからない限り、探索は終わらない。
`.list`で全件集めてから先頭を取る方法も、この範囲では終わらない。

## `any`と`all`で条件を判定する

`if`の条件にある`any`は、条件を満たす要素があれば真になる。
`all`なら、すべての要素が条件を満たすときに真になる。

```yulang
my scores = [85, 50, 90]
say: if any scores < 60: "再試験あり" else: "再試験なし"
say: if all scores > 40: "全員が40点超" else: "40点以下あり"
```

```text
再試験あり
全員が40点超
```

`50`は60未満なので最初の条件が成立する。
2番目の条件は3人の得点をそれぞれ40と比べる。

## `act`で操作を宣言し、`catch`で応答する

`act`は操作の名前と型をまとめる。
`catch`は計算から届く操作を処理する**ハンドラー**（handler）を作る。
操作を起こしたところから先の計算が**継続**で、次の例の`k`に当たる。

```yulang
act price:
    our unit: () -> int

pub bill() = price::unit() + price::unit()

pub fixed(action: [price] _) = catch action:
    price::unit(), k -> fixed(k 120)
    value -> value

say: fixed: bill()
```

```text
240
```

`k 120`は`unit()`が120を返したところから計算を再開する。
継続には今の`catch`が含まれない。
2回目の`unit()`も同じ方法で処理するため、`fixed`で再び包む。
通常の値で終わると`value -> value`がその値を返す。

## `[price]`と`'r`から型を読む

上の例を[`yulang check --types`](./cli.md)で調べると、関数の型に操作の名前が現れる。
型の中の`[ ]`で囲んだ部分を**エフェクト行**という。

```text
bill: () -> [price] int
fixed: 'a [price, 'r] -> ['r] 'a
```

`bill`は`()`を受け取り、`price`の操作を要求して`int`を返しうる。
`fixed`の引数に書いた`[price] _`は、渡された計算の`price`をこの関数で処理してよいことを表す。
ほかのエフェクト`'r`は戻り側にも残る。
`_`は値の型を推論に任せる指定である。

## 継続の呼び出し回数で分岐を制御する

操作を受け取った側は、継続を呼ばずに打ち切ることも、異なる値で何回も再開することもできる。

```yulang
act choice:
    our pick: () -> bool

my both(action: [choice] _) = catch action:
    choice::pick(), k -> both(k true) + both(k false)
    value -> [value]

say: both: if choice::pick(): "表" else: "裏"
```

```text
[表, 裏]
```

`both`は`true`と`false`で1回ずつ再開し、二つのリストを連結する。
打ち切って別の値を返す例は[エラー処理](./errors.md)、捕捉できる操作の条件は[エフェクトの仕様](https://github.com/momota1029/yulang/blob/main/spec/05-effects.md)を参照。

## 関数を渡すときに`[box]`が残る理由

`box`に`get`と`peek`の二つの操作を宣言し、`get`だけを呼ぶ関数`read`を渡してみよう。
内側の`catch`が`get`に応じると1、外側まで届くと9が返る。

```yulang
act box:
    our get: () -> int
    our peek: () -> int

pub on_get(f: () -> [box] _) = catch f():
    box::get(), k -> 1
    x -> x

pub on_peek(f: () -> [box] _) = catch f():
    box::peek(), k -> 1
    x -> x

pub read() = box::get()
pub hit() = on_get read
pub miss() = on_peek read

my outer(n: int, f: () -> [box] _) = catch f():
    box::get(), k -> n
    box::peek(), k -> 2
    x -> x

say: outer 9 hit
say: outer 9 miss
```

```text
1
9
```

`hit`では`on_get`が`get`を受け取る。`miss`では`on_peek`が`get`を素通しし、`outer`が受け取る。
この例を`main.yu`に保存し、[`yulang check --types main.yu`](./cli.md)で二つの型を比べよう。

```text
hit: () -> [box] int
miss: () -> [box] int
```

どちらの型にも`[box]`が残る。引数`f`の型`() -> [box] _`は、呼び出すと`box`のどの操作も要求しうる関数を表す。
`box`を結果の行から消すには、`f()`から結果に至るどの経路でも、`get`と`peek`の両方を処理する必要がある。
`outer`は両方に応じるので、外側に`box`の操作が届くことはない。

`catch box::get()`のように操作を直接書いた場合や、計算引数そのものを捕捉した場合は、操作ごとに何が残るかを調べる。
詳しくは[仕様の「関数引数の潜在行の残余」](https://github.com/momota1029/yulang/blob/main/spec/05-effects.md)を参照。
