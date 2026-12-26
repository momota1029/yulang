# Data frames

A **data frame** (`data_frame`) is a table with named, typed columns.
Each column tracks which rows have missing values.
[`std::stats::dataframe`](https://github.com/momota1029/yulang/blob/main/lib/std/stats/dataframe.yu) keeps a shop that sold zero units distinct from one that reported no figure.

## Read typed CSV columns with `delimited_frame`

Pass `delimited_frame` a separator, the column types in order from left to right, and the text including its header.
Rows and columns start at index 0. The row count excludes the header.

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

`d.ints 1` reads the second column, the number of units sold.
It returns a **series** that pairs the column values with a record of which rows have missing entries.
`options` keeps each value in its original row, using `just` for a value and `nil` for a missing entry.
`required` returns the values alone and stops the program if any are missing.

| Column type | Access at index `j` | Accepted values |
| --- | --- | --- |
| `str_type` | `d.strings j` | Text |
| `int_type` | `d.ints j` | Integers |
| `float_type` | `d.floats j` | Finite floating-point numbers |
| `bool_type` | `d.bools j` | `true`, `TRUE`, `1` or `false`, `FALSE`, `0` |

Empty fields and `NA` count as missing even in text columns.
Reading a column with the wrong accessor, such as `d.strings j` for an integer column, raises an error.
For an existing `list (list str)` with a header, pass the column types and the table to `typed_frame`.
See [reading a numeric column](./numeric.md) to select a single column by name.

## Calculate totals with `zip_present` and select orders with `filter_rows`

Multiply the quantity by the unit price only where both are known.
Add the result as `total` and print orders over 10 as CSV.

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

`zip_present` pairs two columns of equal length by row number.
It skips the multiplication for `Cake` because the price is missing, leaving the total missing too.
`matching` returns true for each match and false for all other rows, including missing entries.
`filter_rows` keeps the rows marked true.

Use `as_column` to name a series and `with_column` to return a new table that includes it.
The new column replaces one of the same name or goes at the end.
`format_delimited ","` returns a string with double quotes around each field and a final newline.
The [order fulfillment example](https://github.com/momota1029/yulang/blob/main/examples/stats/derived_columns.yu) uses `coalesce` to apply the regular price only when the sale price is missing.

## Summarize sales by shop with `grouped` and `summary`

The `grouped [0]` method from [`frame_groups`](https://github.com/momota1029/yulang/blob/main/lib/std/stats/frame_groups.yu) groups rows with the same value in the first column.
Use `summary 1` to summarize the second column, then select the shop, observed count, missing count, and sum.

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

`indices` lists the original row numbers for each shop in the order the shops first appear.
The first pair, `[0, 2]`, identifies the rows where `West` sold 4 and 6 units, for a total of 10.
The sum for `East` is zero. For `North`, every value is missing, so the sum is blank.
The remaining columns are the mean (`mean`), sample standard deviation (`sd`), minimum (`min`), and maximum (`max`).
`sd` is missing for groups with fewer than two observations.

For a table with shop at index 0 and month at index 1, use `grouped [0,1]` to group by both.
To summarize each consecutive run of rows for the same shop, replace `grouped [0]` with `runs [0]`.

## Look up shop names by ID with `join_left`

The `join_left` method from [`frame_join`](https://github.com/momota1029/yulang/blob/main/lib/std/stats/frame_join.yu) keeps every row on the left, even without a match on the right.
Use `[0] [1]` to match the first column on the left to the second on the right.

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

The order for shop 3 has no shop name.
Find it with `join_anti`, which selects the unmatched rows on the left.

| Method | Rows retained |
| --- | --- |
| `join_inner` | All matching pairs |
| `join_left` | Matching pairs and unmatched left rows |
| `join_full` | Matching pairs and unmatched rows from both sides |
| `join_semi` | Each matching left row once |
| `join_anti` | Each unmatched left row once |

Corresponding key columns must have the same type.
A missing key never matches, even if the other key is also missing.
With `join_left`, two entries for the same ID on the right produce two rows for each matching order.

The [sales prediction example](https://github.com/momota1029/yulang/blob/main/examples/stats/dataframe.yu) uses `join_left` to add area names before summarizing sales by area.
See [matching matrix labels by ID](./matrices.md) to align a matrix with another table.

## Fill gaps in temperature readings with `filled` and `interpolate_at`

The temperature was 12 degrees at minute 0 and 20 degrees at minute 4.
Compare four ways to fill the gap at minute 1 using a constant, the previous reading, row spacing, and elapsed time.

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

`filled 0` returns an array with zero in each gap.
`carry_forward` repeats the previous reading, including 20 at minute 5.

`interpolate_rows` treats the rows as equally spaced, so it returns 16, halfway between 12 and 20.
With `interpolate_at`, minute 1 is a quarter of the way through the four-minute interval, giving 14.
Both methods leave `nil` at minute 5 because there is no later reading.

Pass `interpolate_at` a numeric series of times the same length as the readings.
The program stops if any time is missing or fails to increase strictly.
The [example with several sites](https://github.com/momota1029/yulang/blob/main/examples/stats/irregular_readings.yu) interpolates readings at their recorded times within each site.

## Reshape a table with `longer` and `wider`

Use `longer` from [`frame_reshape`](https://github.com/momota1029/yulang/blob/main/lib/std/stats/frame_reshape.yu) to turn one column per weekday into two columns for the day and units sold.
Build a table from equal-length columns with `dataframe`, keep the shop name through the change, then restore the weekday columns with `wider`.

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

For `longer [0] "day" "units"`, every column after the shop name must have the same type.
Each shop's weekdays appear in the original left-to-right order, with a row even for a missing value.

In `wider [0] 1 2`, the shop identifies the row, the day supplies the heading, and the units sold fill the cell.
Headings must be nonempty strings with no missing entries.
If a shop and day appear twice, the program stops with `stats: duplicate pivot cell` even if one value is missing.
