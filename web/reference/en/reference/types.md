# Types and pattern matching

Type annotations specify which values a definition accepts.
Use `my` to take values apart and `case` to choose a branch based on the shape of a value.

## Specify types with `:` and `as`

Write a type after `:` to annotate a name, a parameter, or a return value.
Use `as` to specify a type within an expression.
In an expression, `:` serves as part of a [function call](./functions.md).

```yuami
my count: int = 3
my double(n: int): int = 2 * n
my empty = [] as list int
say: double count
say empty
```

```text
6
[]
```

| Type | Example values | Meaning |
| --- | --- | --- |
| `int` | `42` | Arbitrary-precision integer |
| `rat` | `1 / 2` | Exact rational number |
| `float` | `0.5` | Double-precision floating-point number |
| `bool` | `true`, `false` | Boolean value for conditions |
| `str` | `"blue"` | String |
| `()` | `()` | Empty tuple |
| `list int` | `[2, 3]` | List of integers |
| `opt int` | `just 3`, `nil` | Optional integer |
| `result int str` | `ok 3`, `err "empty"` | Integer on success, string on failure |

## Read function types with `'a` and `->`

A **type variable** such as `'a` can appear directly in an annotation.
The type `'a -> 'a` describes a function whose input and output have the same type.
Use `_` to let the compiler infer the type at that position.

```yuami
my keep(x: 'a): 'a = x
say: keep 7
say: keep "blue"
```

```text
7
blue
```

Read `int -> int -> int` as `int -> (int -> int)`.
Passing one integer returns a function that takes another integer.
A function of type `(int, int) -> int` takes a single tuple containing two integers.
For annotations such as `[console]` to the right of an arrow, see [effect rows](./effects.md).

## Read parentheses, `['e]`, and `where` in the output of `:t`

When a function takes another function as an argument, read the arrow inside parentheses as part of that argument.
For example, the first argument of `(int -> int) -> int -> int` is a function from integers to integers.
Supplying that function leaves `int -> int`.

Here `twice` applies its function argument twice.
Passing [`\.add(1)`](./functions.md) gives a function that adds two to an integer.

```yuami
my twice(f: int -> int, x: int) = f (f x)
my plus_two = twice (\.add(1))
say: plus_two 3
```

```text
5
```

In the [REPL](./cli.md), `:t` (short for `:type`) also shows effects and constraints.

```text
yu> my twice(f: int -> int, x: int) = f (f x)
yu> :t twice
(int ['e] -> ['e] int) -> int -> ['e] int
yu> :t twice (\.add(1))
int -> int
yu> :t say
'a -> [out] () where 'a: Display
```

| Output | Meaning |
| --- | --- |
| `(int ['e] -> ['e] int)` | The type of the function passed to `twice`. The variable `'e` stands for an [effect row](./effects.md). |
| `-> int -> ['e] int` | Supplying the next integer returns an integer with the effects of the function you passed. For `\.add(1)`, the remaining row is empty and Yuami omits it. |
| `'a -> [out] ()` | `say` takes one value of type `'a`, writes output, and returns `()`. |
| `where 'a: Display` | The argument type `'a` must implement [`Display`](./roles.md). |

## Destructure tuples and records with `my`

Access tuple elements by position and record fields by name.
Tuple positions start at `.0`.
The pattern on the left of a `my` binding must match every possible input.

```yuami
my pair = (3, 4)
my (x, y) = pair
my point = { x, y }
my { x: left, y: top } = point
say pair.0
say: left + top
```

```text
3
7
```

Write `(3,)` for a tuple with one element and `{x: 3,}` for a record with one field.
Without the trailing comma, `(3)` evaluates to the integer 3 and `{x: 3}` is a block that calls `x` with 3.

## Fill in record fields with `..`

`{x: 3, ..base}` includes the fields of `base`.
If `base` also contains `x`, the earlier value takes precedence.
A function that requires `{x: int}` also accepts a record with additional fields.

```yuami
my base = { x: 1, y: 2 }
my get_x(p: {x: int}) = p.x
say: get_x { x: 3, ..base }
say: get_x { ..base, x: 3 }
```

```text
3
1
```

When `..base` comes first, Yuami uses `x: 3` only if `base` has no `x` field.
A record expression can contain at most one `..` at its own level.

## Define a named type with `struct`

A `struct` declaration creates a distinct type identified by its name.
To construct a value, write the type name followed by the fields, supplying every field that has no default.
Use `type name = existing_type` to give an existing type an alias.

```yuami
type pixels = int
struct size { width: pixels, height: pixels }
my area(s: size) = s.width * s.height
my icon = size { width: 16, height: 24 }
say: area icon
```

```text
384
```

An integer works directly wherever `pixels` is expected.
The function `area` takes a value of type `size` with fields `width` and `height`.

## Match variants with `enum` and `case`

An `enum` declaration defines a type with several variants.
A `case` expression tries branches in order and returns the value of the first branch whose pattern matches and whose condition holds.
The compiler reports a type error if the branches leave any possible input uncovered.

```yuami
enum stock = sold_out | left int

my describe s = case s:
    stock::sold_out -> "Sold out"
    stock::left n if n < 3 -> "Low stock"
    stock::left _ -> "In stock"

say: describe stock::sold_out
say: describe: stock::left 2
say: describe: stock::left 8
```

```text
Sold out
Low stock
In stock
```

Branches with an `if` condition do not count toward the exhaustiveness check.
The wildcard `_` matches a value without binding a name.
Unless [`use`](./modules.md) imports `sold_out`, the bare pattern `sold_out` binds a new name and matches any value.
Write `stock::sold_out` to match that specific variant.

A `case` expression can also match a [list](./collections.md) by length.
The pattern `[x, ..rest]` binds `x` to the first element and `rest` to the remaining elements.

```yuami
my tail xs = case xs:
    [] -> []
    [_, ..rest] -> rest

say: tail [3, 5, 8]
say: tail [3]
```

```text
[5, 8]
[]
```

The patterns `[]` and `[x]` leave lists of two or more elements uncovered.
Use `[x, ..]` when only the first element matters.
