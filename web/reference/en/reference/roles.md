# Roles and methods

A **role** defines operations that several types can provide under the same names.
For example, when a value's type implements `Display`, `say` prints the string returned by its `.show` method.

## Declare operations with `role` and implement them with `impl`

In `role Label 'a`, the type variable `'a` stands for the type that implements the role.
The `a` in `a.label` represents a value of that type.
`impl Label bool` defines how the method behaves when it receives a `bool`.

```yulang
role Label 'a:
    our a.label: str

impl Label bool:
    our b.label = if b: "occupied" else: "vacant"

impl Label int:
    our n.label = "Room %{n}"

say: 3.label + " " + false.label
```

```text
Room 3 vacant
```

If the call site can see multiple implementations of the same role for the same type, the call is ambiguous and causes an error.
When a method declaration has no body and omits the [effect row](./effects.md) on its return type, its implementation must handle any effects internally.

## Constrain an argument with `where`

`where 'a: Add` requires `'a` to implement `Add`.
The same `+` operator adds integers and concatenates strings.

```yulang
pub double(x: 'a) =
    where 'a: Add
    x + x

say: double 21
say: double "ha"
```

```text
42
haha
```

Passing a value whose type lacks an `Add` implementation causes a type error at the call site.
[`check --types`](./cli.md) also shows constraints that Yulang infers.

## Format values with `Display` and `Debug`

`Display` provides `.show` for user-facing text.
`Debug` provides `.debug` for inspecting the structure of a value.
The `quote` function accepts any value whose type implements `Display` and puts quotation marks around its display text.

```yulang
use std::core::fmt::Display

pub quote(x: 'a) =
    where 'a: Display
    "“" + x.show + "”"

say: quote 42
say: quote "blue"
say: "blue".debug
```

```text
“42”
“blue”
"blue"
```

Ordinary scripts already have `Display` and `Debug` in scope, so the first `use` is optional.
For a `str`, `.show` returns the original string and `.debug` adds double quotes.
[String interpolation](./text.md) also uses `Display`.

## Select fields and methods with `.name`

In `x.name`, `x` is the **receiver**.
Yulang first looks for a field or a method defined with `with:` on the receiver's type.
It then considers methods from roles and effect rows.

```yulang
my title item = item.title
my labels(xs: list 'a) = xs.map (\x -> x.show)

say: title {title: "Monthly report", pages: 8}
say: (labels [1, 2]).join " / "
```

```text
Monthly report
1 / 2
```

`title` accepts a value with a field named `title`.
To call a method specific to lists, annotate the receiver's type as in `labels`.
To call a method on the value inside a reference, [read the value with `$x`](./control.md).

## Set the return type for each implementation with `type`

An **associated type** is a type that depends on the chosen implementation.
Declare its name with `type item` and specify the type with `type item = ...` inside each `impl`.

```yulang
role Unbox 'a:
    type item
    our a.unpack: item

struct box 't { value: 't }

impl Unbox (box 't):
    type item = 't
    our b.unpack = b.value

say: (box { value: 6 }).unpack * 7
say: (box { value: "sun" }).unpack + "rise"
```

```text
42
sunrise
```

Unpacking a `box int` gives an integer, and unpacking a `box str` gives a string.
Yulang cannot select an implementation from the expected return type alone.

## Generate equality and debug output with `derives`

Add `derives Eq, Debug` to a `struct` to generate implementations of both roles.
They use the fields of the struct to compare values and produce debug output.

```yulang
struct point { x: int, y: int } derives Eq, Debug
my p = point { x: 1, y: 2 }
say: p == point { x: 1, y: 3 }
say p.debug
```

```text
false
point { x: 1, y: 2 }
```

`p.debug` returns a string, so `say` can print it.
Writing `say p` requires a `Display` implementation for `point`.

See [Types and pattern matching](./types.md) and the [specification for roles and method selection (in Japanese)](https://github.com/momota1029/yulang/blob/main/spec/06-roles.md).
