# 文字列の照合とパーサー

入力全体が決まった形をしているか調べるには`case`を使う。
先頭だけを読み取って残りを別の処理に渡すには`read_prefix`を使う。

## `~"..."`で語と残りの文字列を取り出す

`:name`は英数字か`_`が1文字以上続く部分を読み取る。
`{name = ..}`を末尾に置くと、空白や記号を含む残り全体を取り出せる。

```yulang
my route line = case line:
    ~"get :key" -> key
    ~"set :key {value = ..}" -> key + "=" + value
    _ -> "対象外"

say: route "get title"
say: route "get title more"
say: route "set title red fox"
```

```text
title
対象外
title=red fox
```

2行目は`title`の後に入力が残るため、最初の分岐に一致しない。
文字列の一部だけを探す場合は[正規表現](./text.md)も使える。

## `rule`で区切りと取り出す値を指定する

`rule { ... }`は、左から順に照合する項目を並べて書く。
途中の`..`は後続が成功する最短の部分を取り出す。

```yulang
my divide s = case s:
    rule { left = .. ":" right = .. } -> left + "/" + right
    _ -> "区切りなし"

say: divide "a:b:c"
say: divide ":b"
say: divide "abc"
```

```text
a/b:c
/b
区切りなし
```

最初の`:`で分けられるため、2個目の`:`は`right`に残る。
区切りの前は空文字列でもよい。

## `*`と`*?`で繰り返し方を選ぶ

`*`は一致する限り繰り返し、後続が失敗しても回数を減らさない。
`*?`は0回から始め、後続が通るまで回数を増やす。

```yulang
my greedy s = case s:
    rule { "a"* "a" } -> true
    _ -> false

my shortest s = case s:
    rule { "a"*? "a" } -> true
    _ -> false

say: greedy "aaa"
say: shortest "aaa"
```

```text
false
true
```

`greedy`は3文字とも反復で消費する。
`shortest`では2回の反復と最後の`"a"`でちょうど入力全体に一致する。

| 書き方 | 回数 | 名前を付けた結果 |
| --- | --- | --- |
| `p*`、`p*?` | 0回以上 | リスト |
| `p+`、`p+?` | 1回以上 | 空でないリスト |
| `p?` | 0回か1回 | `opt` |

## `read_prefix`で入力の先頭だけを読む

`read_prefix 入力 パーサー`は、成功したときに`value`と`rest`を持つ値を[`ok`](./errors.md)で包む。
`value`は照合の結果、`rest`は未消費の文字列である。

```yulang
use std::text::parse::*

my entry = rule { key = word "=" data = word }
case read_prefix "n=12;next" entry:
    ok found -> say: found.value.data + " / " + found.rest
    err _ -> say "読み取り失敗"
```

```text
12 / ;next
```

名前を付けた項目があるときは、その項目だけを持つ`record`が`value`になる。
`rule { word "=" word }`なら、値を返す二つの項目が順に組になる。

[文字列の照合の仕様](https://github.com/momota1029/yulang/blob/main/spec/09-parser-dsl.md)には、選択や照合のやり直しの条件もある。
