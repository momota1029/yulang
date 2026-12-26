# Arrays, matrices, and statistics

Use `array` for frequent access by index, and `vec` and `mat` for dot products and matrix multiplication.
In Yulang 0.2.0-preview, `std::stats` summarizes sequences of numbers and `std::bioc::matrix` summarizes rows and columns.
Use [data frames](./dataframes.md) to give CSV columns types and [matrices with IDs](./matrices.md) to line up columns in different orders.

## Choose between `array` and `list`

An `array int` stores integers for fast access by index.
A function that accepts a [`list`](./collections.md) of the same element type also accepts an array.
Concatenating with `+` returns a `list` even when both operands are arrays.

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

The type of `joined` is `list int`, so you cannot pass it directly to a function that requires an `array int`.
Spread the elements with `[..joined]` and use a [type annotation](./types.md) to build the new sequence as an array.

## Add vectors and compute dot products with `vec` and `dot`

`vec` builds a vector from a sequence of numbers.
For vectors of equal length, `x + y` adds corresponding components and `dot x y` sums their products.
Use the same element type for both vectors.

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

The dot product of two empty vectors is zero.
If the vectors have different lengths, both addition and the dot product abort the program at runtime.

## Multiply matrices with `mat` and `*`

`mat` builds a matrix from its rows in top-to-bottom order.
If `x` is a vector, `a * x` takes the dot product of each row of `a` with `x` and returns the results as a vector.
If `b` is a matrix, each entry in `a * b` is the dot product of a row of `a` and a column of `b`.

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

The number of columns on the left must equal the vector length or the number of matrix rows on the right.
In both examples that number is 3.
A mismatch aborts the program at runtime with `incompatible dimensions`.
Rows of unequal length cause the program to abort when it builds the matrix.

`mat []` has zero rows and zero columns.
`mat [[], []]` has two rows and zero columns.
The [array and matrix specification (in Japanese)](https://github.com/momota1029/yulang/blob/main/spec/04b-arrays.md) lists the requirements for each operation.

## Compute means, quantiles, and variance with `std::stats`

`mean` returns the arithmetic mean, and `median` returns the median.
In `quantile p xs`, `p` is a probability from 0 to 1 inclusive.
Use 0.75 for the third quartile.
For a summary that includes the count, minimum, and maximum, call `describe`.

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

`quantile` sorts the `n` values in ascending order and interpolates linearly at the zero-based position `(n - 1) * p`.
Here the position is 2.25, a quarter of the way from 4 to 11.
The result is 5.75.

These functions take a nonempty `list float` of finite numbers.
For example, `mean []` stops execution with `stats: empty sample`.
The `sd` field of `describe` holds the sample standard deviation.
For one value, `sd` is `nil`.
For two or more, `sd` holds the standard deviation wrapped in [`just`](./errors.md).

A list of numeric literals works as written.
If `xs` already has type `list int`, convert it with `xs.map: \x -> 1.0 * x`.
To call `xs.mean`, import the methods with `use std::stats::methods::*`.

For variance, choose the function by its denominator.
`variance` divides the sum of squared deviations by `n - 1`, so it needs at least two values.
`pvariance` divides by `n`.

```yulang
use std::stats::{variance, pvariance}

my xs = [2, 4]
say (variance xs, pvariance xs)
```

```text
(2.0, 1.0)
```

## Skip missing CSV values with `numeric_column` and `select`

`delimited` in `std::stats::table` builds a table from a delimiter and a string with a header row.
`numeric_column` takes a column name and a table.
It returns the numbers in `values` and a flag for each row in `present`.
Blank fields and `NA` count as missing.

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

`values` uses zero as a placeholder for missing data.
Selecting rows where `present` is true keeps the 0 from Monday and the 6 from Wednesday.
If every value is missing, the `[]` branch of `case` handles the empty list without calling `mean`.

Use `required_column` for columns that must have a value in every row.
The [statistics guide (in Japanese)](https://github.com/momota1029/yulang/blob/main/examples/stats/README.md) shows how to select the same rows across columns, run statistical tests, and fit regression models.

## Find row and column means with `std::bioc::matrix`

`row_means` returns one mean per row in order, and `col_means` returns one per column.
For arrays, pass the table as an `array (array float)`.
The table must have at least one row and one column, equal row lengths, and only finite numbers.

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

A table with two rows and three columns gives two row means and three column means.
The [guide to annotated matrices (in Japanese)](https://github.com/momota1029/yulang/blob/main/examples/bioc/README.md) shows how to select measurements along with their row or column names.
