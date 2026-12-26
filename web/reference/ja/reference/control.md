# 条件分岐、反復、参照

条件に応じて値を選ぶには`if`、要素を順に処理するには`for`、途中で値を返すには`sub:`と`return`を使う。

## `if`で条件に合う値を選ぶ

`if`と`elsif`は`bool`型の条件を上から順に試す。
最初に`true`になった分岐の値を返し、どれも成立しなければ`else`の値を返す。

```yulang
my sign n =
    if n < 0: "負"
    elsif n == 0: "零"
    else: "正"
say: sign 0
say: if 3 < 5: 3
say: if 7 < 5: 7
```

```text
零
just 3
nil
```

`else`を省くと結果は[`opt`型](./errors.md)になる。
条件が成立したときは値を`just`で包み、成立しなければ`nil`を返す。
後置の`式 if 条件`も同じ結果になり、`else`は付けられない。
`say: n if ready`では`say`の呼び出し全体に条件がかかる。
`opt`の値を表示するには`say(n if ready)`と書く。

## `for`で範囲や`list`を走査する

`for x in xs:`は、`xs`の要素を順に`x`として受け取る。
`..`は終点を含み、`..<`は終点を含まない。

```yulang
for n in 1..3:
    say n
for n in 1..<3:
    say n
```

```text
1
2
3
1
2
```

`for`自体の値は`()`である。
範囲や`list`のほか、[`role`](./roles.md)の`Fold`を実装した値を走査できる。
各回の結果を集めるには[`map`](./collections.md)を使う。

## `next`、`last`、`redo`で反復を制御する

| 操作 | 続行する位置 |
| --- | --- |
| `next` | 次の要素の処理 |
| `last` | ループの直後 |
| `redo` | 同じ要素の処理の先頭 |

`0..`には上限がない。
次の例は2を飛ばし、4に達した時点で走査を終える。

```yulang
for n in 0..:
    next if n == 2
    last if n == 4
    say n
```

```text
0
1
3
```

`redo`より前に行った出力や更新は残る。
次の例では一つの要素を2回処理する。

```yulang
my $count = 0
for x in [5]:
    &count += 1
    say x
    redo if $count < 2
```

```text
5
5
```

2回目には`$count`が2になるため、`redo`を実行せずに終わる。

## `sub:`と`return`で途中の値を返す

`return x`は実行中の計算を囲む直近の`sub:`を抜け、その結果を`x`にする。
`last`は値を受け取らない。
探索中に見つけた値を返すなら、`for`の外側を`sub:`で囲む。

```yulang
my first_over limit xs = sub:
    for x in xs:
        if x > limit: return just x
    nil
say: first_over 5 [2, 8, 6]
say: first_over 9 [2, 8, 6]
```

```text
just 8
nil
```

関数やラムダを定義しても、暗黙の`sub:`は入らない。
関数の中で`return`を使うと、呼び出し元の`sub:`まで届くことがある。
呼び出し元の操作をどこで受け取るかは[エフェクトと探索](./effects.md)を参照。

## `$x`で読み、`&x`で更新する

`my $x = 初期値`は値を更新できる**参照**を作る。
`$x`は現在の値を読み出し、`&x = 式`は式の値を書き込む。
`my x = 初期値`で付けた名前には`$x`や`&x`を使えない。

```yulang
my $total = 0
for price in [120, 80, 50]:
    &total += price
say $total
&total = 0
say $total
```

```text
250
0
```

`&total += price`は`$total`を読み、`price`を足して書き戻す。
`-=`、`*=`、`/=`も対応する[演算子](./operators.md)で計算する。

## `&p.x`で一つの項目を更新する

`&p.x = 値`は[`record`や`struct`](./types.md)の既存の必須項目`x`だけを書き換える。
新しい項目を追加することはできない。

```yulang
my $p = { x: 1, y: 2 }
my before = $p
&p.x = 5
say before.x
say $p.x
say $p.y
```

```text
1
5
2
```

先に読み出した`before`の値は変わらない。
同じ参照を別の名前で扱うには`my &other = &p`と書く。
