# リスト、マップ、集合

要素を並べるには`list`、キーから値を引くには`std::data::map`、重複を除くには`std::data::set`を使う。
0.2.0-previewでは、この3種類の値を同じ`fold`で集計できる。

## `list`の要素を`[i]`、`first`、`last`で読む

`xs[i]`は先頭を0として`i`番目の要素を返す。
`xs`と`[`の間に空白を入れると、`xs`にリストを引数として渡す式になる。

`first`と`last`は先頭と末尾の要素を[`opt`](./errors.md)で返す。
空のリストではどちらも`nil`になる。

```yuami
my xs = [10, 20, 30]
my empty: list int = []
say xs[1]
say xs.first
say xs.last
say empty.first
```

```text
20
just 10
just 30
nil
```

負の添字や要素数以上の添字で読むと、プログラムが異常終了する。
`catch`では回復できない。

## `..`と`..<`で範囲を作る

`a..b`は末尾の`b`を含み、`a..<b`は含まない。
リストの中の`..xs`は、`xs`の要素を走査順にその位置へ挿入する。

```yuami
my days = 1..3
my indices = 0..<3
say [..days]
say [..indices]
say [0, ..days, 4]
```

```text
[1, 2, 3]
[0, 1, 2]
[0, 1, 2, 3, 4]
```

`..xs`には走査順を定める`Fold`を実装した値を渡せる。
`1..`のような上限のない範囲をすべて展開しようとすると、リストの構築が終わらない。
途中で打ち切るには[`for`と`last`](./control.md)を使う。

## `xs[1..]`、`xs[1..2]`、`xs[1..<2]`でリストの一部を取り出す

`xs[i]`は要素を一つ返す。
添字を範囲にすると、該当する要素を元の順に並べたリストを返す。
要素が一つでも結果はリストになる。

| 書き方 | 取り出す位置 |
| --- | --- |
| `xs[i..]` | `i`から末尾まで |
| `xs[i..j]` | `i`以上`j`以下 |
| `xs[i..<j]` | `i`以上`j`未満 |

次の例では、位置0から3に10、20、30、40が入っている。

```yuami
my xs = [10, 20, 30, 40]
say xs[1]
say xs[1..]
say xs[1..2]
say xs[1..<2]
say xs[-2..1]
say xs[2..99]
say xs[4..]
say xs[3..1]
```

```text
20
[20, 30, 40]
[20, 30]
[20]
[10, 20]
[30, 40]
[]
[]
```

範囲はリストの中に収まるように切り詰める。
負の位置は先頭より前を指す。
リストと重ならない範囲や、始点が終点より後にある範囲では`[]`を返す。
たとえばこのリストで`xs[4..]`は空になるが、`xs[4]`を読むと異常終了する。

## `map`で各要素を変換する

`xs.map f`は各要素に`f`を適用し、結果を走査順に並べたリストを返す。
空のときは`f`を呼ばずに`[]`を返す。
範囲からも直接呼び出せる。

```yuami
my square x = x * x
say: [3, 1, 3].map square
say: (1..4).map square
say: (0..<0).map square
```

```text
[9, 1, 9]
[1, 4, 9, 16]
[]
```

## `fold`で集計や絞り込みを行う

`xs.fold initial step`は`initial`から始め、各要素に対して`step`を呼ぶ。
`step`の第1引数はそれまでの結果、第2引数は今回の要素である。
空のときは初期値をそのまま返す。

```yuami
my scores = [80, 45, 90]
say: scores.fold 0: \total n -> total + n
say: scores.fold []: \out n ->
    if n < 60: out else: out + [n]
```

```text
215
[80, 90]
```

最初の`fold`では、初期値を0として各得点を足す。
次の`fold`では、空のリストから始めて60点以上の得点だけを末尾に加える。
条件に合う組み合わせを列挙するには[`each`と`guard`](./effects.md)も使える。

## `std::data::map`でキーから値を引く

`from_list less pairs`は、比較関数`less`と、キーと値を組にしたリスト`pairs`からマップを作る。
比較関数は一貫した順序を与え、`a`が`b`に先行するときに`less a b`が真になるように書く。
`get m key`は値があれば`just`で包み、なければ`nil`を返す。

```yuami
use std::data::map::*

my less a b = a < b
my stock = from_list less [("tea", 8), ("coffee", 5)]
my next_stock = insert stock "tea" 6
say: get stock "tea"
say: get stock "milk"
say: to_list next_stock
```

```text
just 8
nil
[(coffee, 5), (tea, 6)]
```

`insert`は新しいマップを返す。
同じキーに対しては後から渡した組が残り、元の`stock`の値は変わらない。

`to_list`はキーの順に組を返す。
`fold`も同じ順に、キーと値の組を一つずつ渡す。

## `std::data::set`で重複を除く

`from_list less items`は比較関数に従って要素を並べ、同じ要素を一つにまとめる。
`less a b`と`less b a`がともに偽なら同じと判定し、後から渡した要素を残す。
`contains`は要素の有無、`size`は要素数を返す。

```yuami
use std::data::set::*

my less a b = a < b
my ids = from_list less [3, 1, 3, 2]
say: contains ids 3
say: size ids
say: to_list: remove ids 2
say: to_list ids
```

```text
true
3
[1, 3]
[1, 2, 3]
```

集合から要素を取り除く`remove`は新しい集合を返し、元の集合を変えない。
存在しない要素を指定した場合、返る集合の内容は元の集合と同じになる。

[マップと集合の仕様](https://github.com/momota1029/yuami/blob/main/spec/08-errors-std.md)には、比較関数を呼ぶ順序も定められている。
