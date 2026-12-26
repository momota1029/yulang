# 配列、行列と統計

添字で値を頻繁に読み出すには`array`、内積や行列積には`vec`と`mat`を使う。
0.2.0-previewの標準ライブラリでは、`std::stats`で数値列を、`std::bioc::matrix`で表の行と列を集計できる。
[データフレーム](./dataframes.md)では列の型を指定してCSVを読み、[ID付きの行列](./matrices.md)では列の順序が違う表を照合する。

## `array`と`list`を使い分ける

`array int`は、添字で高速に読み出せる整数の配列である。
同じ要素型の[`list`](./collections.md)を受け取る関数にも渡せる。
一方、`+`で連結した結果は両辺が配列でも`list`になる。

```yulang
my samples: array int = [6, 8]
my joined: list int = samples + [10]
my copied: array int = [..joined]
say samples[1]
say joined
say copied[2]
```

```text
8
[6, 8, 10]
10
```

`list int`の`joined`をそのまま`array int`として使うことはできない。
`[..joined]`で要素を展開し、[型注釈](./types.md)で新しく作る並びを配列に指定する。

## `vec`の和と`dot`による内積を求める

`vec`は数値の並びからベクトルを作る。
同じ長さのベクトルに対し、`x + y`は成分ごとの和、`dot x y`は対応する成分の積の和を返す。
両辺の要素型はそろえる。

```yulang
my x = vec [1, 2, 3]
my y = vec [4, 5, 6]
say: x + y
say: dot x y
my empty: vec int = vec []
say: dot empty empty
```

```text
vec [5, 7, 9]
32
0
```

空のベクトル同士の内積は0になる。
長さの異なるベクトルを足したり、内積を求めたりすると実行時に異常終了する。

## `mat`と`*`で行列積を求める

`mat`は各行を上から順に並べた値から行列を作る。
`a * x`の右辺がベクトルなら、`a`の各行と`x`の内積を並べたベクトルを返す。
右辺が行列なら、左の各行と右の各列の内積を並べた行列を返す。

```yulang
my a = mat [[1, 2, 3], [4, 5, 6]]
my x = vec [1, 0, 1]
my b = mat [[1, 0], [0, 1], [1, 1]]
say: a * x
say: a * b
```

```text
vec [4, 10]
mat [[4, 5], [10, 11]]
```

左の列数は右のベクトルの長さ、または右の行列の行数に合わせる。
例ではいずれも3である。
この数が一致しないと、実行時に`incompatible dimensions`と表示して異常終了する。
各行の長さがそろわない場合も、行列を作る時点で異常終了する。

`mat []`は0行0列、`mat [[], []]`は2行0列になる。
[配列と行列の仕様](https://github.com/momota1029/yulang/blob/main/spec/04b-arrays.md)に演算ごとの条件がある。

## `std::stats`で平均、分位点、分散を求める

`mean`は平均、`median`は中央値を返す。
`quantile p xs`の`p`は0から1までの確率で、0.75を指定すると第3四分位数になる。
`describe`は件数や最小値、最大値などを一度に返す。

```yulang
use std::stats::{mean, median, quantile, describe}

my xs = [2, 3, 4, 11]
say (mean xs, median xs)
say: xs | quantile 0.75
my summary = describe xs
say (summary.n, summary.min, summary.max)
say: describe([5]).sd
```

```text
(5.0, 3.5)
5.75
(4, 2.0, 11.0)
nil
```

分位点を求めるときは、`n`件の値を昇順に並べる。
先頭を0とした位置`(n - 1) * p`で線形補間する。
ここでは位置が2.25なので、4から11までの差の4分の1を4に足す。

これらの関数には、有限の数だけを並べた空でない`list float`を渡す。
たとえば`mean []`では、`stats: empty sample`を表示して実行が中断する。
`describe`の標本標準偏差`sd`は1件なら`nil`、2件以上なら[`just`](./errors.md)に値が入る。

数値リテラルの列はそのまま渡せる。
型がすでに`list int`に決まった列は`xs.map: \x -> 1.0 * x`で変換できる。
`xs.mean`と書くには`use std::stats::methods::*`でメソッドを読み込む。

分散を求める場合は、分母で関数を選ぶ。
`variance`は偏差の二乗和を`n - 1`で割るので、2件以上の値が必要になる。
`pvariance`は`n`で割る。

```yulang
use std::stats::{variance, pvariance}

my xs = [2, 4]
say (variance xs, pvariance xs)
```

```text
(2.0, 1.0)
```

## `numeric_column`と`select`でCSVの欠損を除く

`std::stats::table`の`delimited`は、区切り文字と見出し付きの文字列から表を作る。
`numeric_column`は列名と表を受け取り、数値の列`values`と、値の有無を示す列`present`を返す。
空欄と`NA`は欠損になる。

```yulang
use std::stats::{mean, select}
use std::stats::table::{delimited, numeric_column}

my table = delimited "," "day,value\nMon,0\nTue,NA\nWed,6\nThu,\n"
my col = numeric_column "value" table
my measured = select col.present col.values
say col.present
say measured
case measured:
    [] -> say "no data"
    _ -> say: mean measured
```

```text
[true, false, true, false]
[0.0, 6.0]
3.0
```

欠損位置の`values`には仮の0が入る。
`select`で`present`が真の行を選べば、月曜日の0と水曜日の6が残る。
すべて欠損なら、`case`の`[]`の分岐で`mean`を呼ばずに済む。

欠損を許さない列には`required_column`を使う。
[統計解析の手引き](https://github.com/momota1029/yulang/blob/main/examples/stats/README.md)には、複数列から同じ行を選ぶ例や検定、回帰の例がある。

## `std::bioc::matrix`で行と列の平均を求める

`row_means`は各行、`col_means`は各列の平均を順に返す。
配列を使う場合は`array (array float)`で表を渡す。
各行の長さをそろえた1行1列以上の表に、有限の数だけを並べる。

```yulang
use std::bioc::matrix::*

my readings: array (array float) = [[2, 6, 7], [4, 8, 9]]
say readings.row_means
say readings.col_means
```

```text
[5.0, 7.0]
[3.0, 7.0, 8.0]
```

2行3列の表なので、行ごとの平均は2個、列ごとの平均は3個になる。
測定値と行名や列名を一緒に選ぶには、[注釈のある行列の手引き](https://github.com/momota1029/yulang/blob/main/examples/bioc/README.md)を参照。
