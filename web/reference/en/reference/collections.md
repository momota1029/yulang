# Lists, maps, and sets

Use a `list` to keep elements in order, `std::data::map` to look up values by key, and `std::data::set` to remove duplicates.
In Yuami 0.2.0-preview, `fold` works on all three.

## Read list elements with `[i]`, `first`, and `last`

`xs[i]` returns the element at index `i`, starting at zero.
A space before `[` changes the meaning.
In `xs [i]`, Yuami calls `xs` with the list `[i]` as its argument.

`first` and `last` return the first and last elements as [`opt`](./errors.md) values.
Both return `nil` for an empty list.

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

A negative index or an index greater than or equal to the list length aborts the program.
`catch` cannot recover from an out-of-bounds access.

## Build ranges with `..` and `..<`

The range `a..b` includes `b`, and `a..<b` excludes it.
Inside a list, `..xs` inserts the elements of `xs` in iteration order.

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

The spread expression `..xs` accepts any value that implements `Fold`, which defines the iteration order.
Spreading an unbounded range such as `1..` into a list never finishes.
Use [`for` and `last`](./control.md) to stop iterating early.

## Slice a list with `xs[1..]`, `xs[1..2]`, and `xs[1..<2]`

`xs[i]` returns one element.
A range subscript returns a list of matching elements in their original order.
Even a single match produces a list.

| Form | Positions included |
| --- | --- |
| `xs[i..]` | From `i` through the end of the list |
| `xs[i..j]` | From `i` through `j`, including `j` |
| `xs[i..<j]` | From `i` up to but excluding `j` |

Here positions 0 through 3 hold 10, 20, 30, and 40.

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

Yuami clips the range to the valid positions in the list.
Negative positions lie before the first element.
A range outside the list or one that starts past its end returns `[]`.
For this list, `xs[4..]` is empty, whereas reading `xs[4]` aborts the program.

## Transform each element with `map`

`xs.map f` applies `f` to each element and returns a list of the results in iteration order.
On empty input, `map` returns `[]` without calling `f`.
You can also call `map` directly on a range.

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

## Sum or filter elements with `fold`

`xs.fold initial step` starts with `initial` and calls `step` once per element.
The first argument to `step` is the result so far.
The second is the current element.
For empty input, `fold` returns `initial` unchanged.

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

The first `fold` starts at zero and adds each score to the total.
The second starts with an empty list and appends only scores of 60 or higher.
To find combinations that meet a condition, see [`each` and `guard`](./effects.md).

## Look up values by key with `std::data::map`

`from_list less pairs` builds a map from a comparison function `less` and a list of key-value pairs.
The comparison must define a consistent order.
Define `less a b` so it returns `true` when `a` comes before `b`.
If the key exists, `get m key` returns its value wrapped in `just`.
Otherwise it returns `nil`.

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

`insert` returns a new map.
For a repeated key, the last pair wins.
The original `stock` still has 8 units of tea.

`to_list` returns the pairs in key order.
`fold` visits one pair at a time in the same order.

## Remove duplicates with `std::data::set`

`from_list less items` orders the elements using `less` and keeps one copy of each distinct element.
If both `less a b` and `less b a` are false, the set treats the elements as equal and keeps the later one.
`contains` tests membership, and `size` counts the elements.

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

`remove` returns a new set and leaves the original unchanged.
If the element is absent, the two sets have the same contents.

The [map and set specification (in Japanese)](https://github.com/momota1029/yuami/blob/main/spec/08-errors-std.md) also defines the order of calls to the comparison function.
