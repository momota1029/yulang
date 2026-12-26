# データフレームで表を扱う

**データフレーム**（`data_frame`）は、各列に名前と型があり、列ごとに欠損の位置を記録する表である。
[`std::stats::dataframe`](https://github.com/momota1029/yulang/blob/main/lib/std/stats/dataframe.yu)を使うと、販売数が0の店と販売数が分からない店を区別したまま集計できる。

## `delimited_frame`でCSVの列に型を付ける

`delimited_frame`に区切り文字、左から順に並べた列の型、見出し付きの文字列を渡す。
行番号と列番号は0から始まり、見出しは行数に含めない。

```yulang
use std::stats::dataframe::*

my d = delimited_frame "," [str_type,int_type,bool_type]
    "shop,units,open\nEast,0,true\nWest,NA,true\nEast,4,false"
say (d.nrows, d.ncols)
say: (d.ints 1).options
say: (d.bools 2).required
```

```text
(3, 3)
[just 0, nil, just 4]
[true, true, false]
```

`d.ints 1`は2列目の販売数を取り出す。
このように、1列分の値と各行の欠損の有無をまとめたものを**系列**と呼ぶ。
`options`は値があれば`just`、欠損なら`nil`をその行の位置に残す。
`required`は値だけを取り出し、欠損が一つでもあれば処理を中断する。

| 列の型 | 列番号`j`からの取り出し方 | 読み込む値 |
| --- | --- | --- |
| `str_type` | `d.strings j` | 文字列 |
| `int_type` | `d.ints j` | 整数 |
| `float_type` | `d.floats j` | 有限の浮動小数点数 |
| `bool_type` | `d.bools j` | `true`、`TRUE`、`1`または`false`、`FALSE`、`0` |

空欄と`NA`は文字列の列でも欠損になる。
整数列を`d.strings j`で取り出すなど、列の型を取り違えるとエラーになる。
見出し付きの`list (list str)`を変換するには、`typed_frame`に列の型の並びと表を渡す。
1列だけを名前で読み出す方法は[数値列の読み込み](./numeric.md)を参照。

## `zip_present`で金額を計算し、`filter_rows`で注文を絞る

数量`qty`と単価`price`を、両方の値がある行だけで掛け合わせる。
金額を`total`列に追加し、10を超えた注文をCSVで出力する。

```yulang
use std::stats::dataframe::*

my d = delimited_frame "," [str_type,int_type,int_type]
    "item,qty,price\nTea,2,4\nJam,3,5\nCake,1,NA"
my total = (d.ints 1).zip_present (d.ints 2): \qty price -> qty*price
my orders = d.with_column: total.as_column "total"
my large = orders.filter_rows: total.matching: \x -> x > 10
say total.options
print: large.format_delimited ","
```

```text
[just 8, just 15, nil]
"item","qty","price","total"
"Jam","3","5","15"
```

`zip_present`は同じ長さの2列を行番号で対応させる。
`Cake`には単価がないので、掛け算を行わず金額を欠損にする。
`matching`は条件に合う行を真、欠損を含む残りの行を偽にし、`filter_rows`は真の行だけを残す。

`as_column`で系列に名前を付け、`with_column`でその列を加えた新しい表を作る。
同名の列があればその位置で置き換え、なければ末尾に加える。
`format_delimited ","`は各セルを二重引用符で囲み、末尾の改行も含めた文字列を返す。
[在庫と価格から請求額を決める例](https://github.com/momota1029/yulang/blob/main/examples/stats/derived_columns.yu)では、`coalesce`で特価が欠けた行だけに通常価格を使う。

## `grouped`と`summary`で店舗ごとに集計する

[`frame_groups`](https://github.com/momota1029/yulang/blob/main/lib/std/stats/frame_groups.yu)の`grouped [0]`は、先頭の列の値が同じ行をまとめる。
`summary 1`で2列目の販売数を集計し、店名、値のある件数、欠損数、合計を取り出す。

```yulang
use std::stats::dataframe::*
use std::stats::frame_groups::*

my d = delimited_frame "," [str_type,int_type]
    "shop,units\nWest,4\nEast,NA\nWest,6\nEast,0\nNorth,NA"
my groups = d.grouped [0]
my report = groups.summary 1
say groups.indices
print: (report.select_columns_at [0,1,2,3]).format_delimited ","
```

```text
[[0, 2], [1, 3], [4]]
"shop","n","missing","sum"
"West","2","0","10"
"East","1","1","0"
"North","0","1",""
```

`indices`は元の表の行番号を店ごとにまとめ、店が最初に現れた順に返す。
先頭の`[0, 2]`は、`West`の販売数4と6を合わせて10にした行の組である。
`East`の合計は0だが、`North`は販売数がすべて欠損なので合計も空欄になる。
平均`mean`、標本標準偏差`sd`、最小値`min`、最大値`max`も集計表に続く。
`sd`は値が2件に満たないと欠損になる。

列番号0が店舗、列番号1が月の表なら、`grouped [0,1]`で店舗と月の組ごとに集計できる。
同じ店の行が連続する区間ごとに集計する場合は、`grouped [0]`を`runs [0]`に替える。

## `join_left`で店舗IDから店名を引く

[`frame_join`](https://github.com/momota1029/yulang/blob/main/lib/std/stats/frame_join.yu)の`join_left`は、対応する行が右の表になくても左の行を残す。
左の表で店舗IDが先頭、右の表で店舗コードが2列目なら、キーの列番号を`[0] [1]`と指定する。

```yulang
use std::stats::dataframe::*
use std::stats::frame_join::*

my orders = delimited_frame "," [int_type,int_type]
    "id,qty\n2,3\n1,4\n3,2"
my shops = delimited_frame "," [str_type,int_type]
    "name,code\nEast,1\nWest,2"
my rows = orders.join_left [0] [1] shops
print: rows.format_delimited ","
say: ((orders.join_anti [0] [1] shops).ints 0).required
```

```text
"id","qty","name"
"2","3","West"
"1","4","East"
"3","2",""
[3]
```

店舗IDが3の注文には店名が付かない。
この注文を探すには、`join_anti`で一致しなかった左の行を取り出す。

| メソッド | 残す行 |
| --- | --- |
| `join_inner` | 一致する組すべて |
| `join_left` | 一致する組と、相手のない左の行 |
| `join_full` | 一致する組と、相手のない左右の行 |
| `join_semi` | 一致する左の行だけを各1回 |
| `join_anti` | 一致しない左の行だけを各1回 |

左右のキーは同じ型にそろえる。
キーに欠損を含む行は一致しない。
両方のキーに欠損がある場合も同じである。
`join_left`で右に同じIDが2件あれば、該当する注文も2行になる。

[店舗別の売上を予測する例](https://github.com/momota1029/yulang/blob/main/examples/stats/dataframe.yu)では、`join_left`で地区名を加えてから地区ごとに売上を集計する。
行列と別の表のIDを対応させる方法は[行列と識別子](./matrices.md)を参照。

## `filled`と`interpolate_at`で気温の欠損を補う

気温は測定開始時が12度、4分後が20度だった。
1分後の欠損を、定数、直前の値、行間隔、実際の時刻を使って補い、結果を比べる。

```yulang
use std::stats::dataframe::*

my d = delimited_frame "," [int_type,float_type]
    "minute,temp\n0,12\n1,NA\n4,20\n5,NA"
my temp = d.floats 1
say: temp.filled 0
say: temp.carry_forward.options
say: temp.interpolate_rows.options
say: (temp.interpolate_at (d.ints 0)).options
```

```text
[12.0, 0.0, 20.0, 0.0]
[just 12.0, just 12.0, just 20.0, just 20.0]
[just 12.0, just 16.0, just 20.0, nil]
[just 12.0, just 14.0, just 20.0, nil]
```

`filled 0`は欠損を0に置き換えた配列を返す。
`carry_forward`は直前の値を引き継ぎ、5分後の行にも20を入れる。

`interpolate_rows`は前後の行が等間隔だと考え、12と20の中間の16を返す。
`interpolate_at`は実際の時刻を使い、1分後には温度差8度の4分の1を12度に足して14度とする。
5分後には後続の測定値がないため、どちらの補間でも`nil`のまま残る。

`interpolate_at`に渡す時刻は、値の系列と同じ長さの数値の系列にする。
時刻が欠けている場合や、前の時刻と同じかそれより早い場合は処理を中断する。
[複数地点の記録を補間する例](https://github.com/momota1029/yulang/blob/main/examples/stats/irregular_readings.yu)では、地点ごとにその地点の測定時刻を使う。

## `longer`と`wider`で表の縦横を変換する

[`frame_reshape`](https://github.com/momota1029/yulang/blob/main/lib/std/stats/frame_reshape.yu)の`longer`で、曜日別の列を曜日と販売数の2列にまとめる。
`dataframe`で同じ長さの列から表を作り、店名を残して変換した後、`wider`で曜日別の列に戻す。

```yulang
use std::stats::dataframe::*
use std::stats::frame_reshape::*

my d = dataframe [str_column "shop" ["East","West"],
    int_column "Mon" [0,4], opt_int_column "Tue" [just 3,nil]]
my days = d.longer [0] "day" "units"
print: days.format_delimited ","
my wide = days.wider [0] 1 2
print: wide.format_delimited ","
```

```text
"shop","day","units"
"East","Mon","0"
"East","Tue","3"
"West","Mon","4"
"West","Tue",""
"shop","Mon","Tue"
"East","0","3"
"West","4",""
```

`longer [0] "day" "units"`では、先頭の店名以外の列に同じ型を使う。
曜日は元の表で左から並んでいた順に取り出す。
販売数の欠けた曜日も1行として残す。

`wider [0] 1 2`では、店名を行の識別子、曜日を見出し、販売数をセルの値にする。
見出しに使う列は文字列の列にする。
空文字列と欠損は使えない。
同じ店と曜日の組が2回現れると、片方の販売数が欠損でも`stats: duplicate pivot cell`で処理を中断する。
