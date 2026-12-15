# Values and functions

This page walks through numbers and strings, lists, tuples and records, functions, patterns, structs, and mutable bindings.
Every example was run with `yulang run`, and its output is shown below it.

## Numbers and strings

Dividing integers gives a rational number when the division is not exact.
Mixing floats and integers gives a float.

```yulang
say: 7 / 2
say: 7.0 / 2.0
say: 1 + 2.5
```

```text
7/2
3.5
3.5
```

Inside a string, `%{...}` embeds the value of an expression.
`.show` turns a value into a display string, and `.len` returns the number of characters.

```yulang
my name = "Yulang"
say "hello, %{name}"
say: "length: " + name.len.show
```

```text
hello, Yulang
length: 6
```

Strings compare in Unicode code point order.

```yulang
say: "apple" < "banana"
say: "b" < "a"
```

```text
true
false
```

## Lists, tuples, and records

Lists are written `[...]`, tuples `(...)`, and records `{ name: value }`.

```yulang
my xs = [1, 2, 3]
say: xs.map (\x -> x * 10)
say: xs.fold 0 (\acc x -> acc + x)

my pair = (1, "one")
my (n, word) = pair
say n
say word

my person = { name: "Ada", age: 36 }
say person
say: person.name
my { name, age } = person
say: age + 1
```

```text
[10, 20, 30]
6
1
one
{age: 36, name: "Ada"}
Ada
37
```

The left-hand side of a binding can be a pattern, such as `(n, word)` or `{ name, age }`.
`\x -> x * 10` is an anonymous function.
A record is displayed with its fields in name order.

## Functions

Listing arguments on the left of `my` makes a function. Passing only some of the arguments gives a function that waits for the rest.

```yulang
my add x y = x + y
my add1 = add 1
say: add1 41

my fact n = if n == 0: 1 else: n * fact (n - 1)
say: fact 10
```

```text
42
3628800
```

A record pattern with defaults for its fields gives named, optional arguments.
The defaults are evaluated from left to right, and later fields can refer to earlier ones.

```yulang
my area {width = 1, height = 2} = width * height
say: area { width: 3 }
say: area {}
say: area { width: 3, height: 4 }

my f {a = 1, b = a + 1, c = b + 1} = (a, b, c)
say: f {}
say: f { a: 10 }
```

```text
6
2
12
(1, 2, 3)
(10, 11, 12)
```

## case and patterns

`case` tries each pattern in order and takes the first arm that matches.
An arm with `if` is taken only when its condition is true.

```yulang
my sign n = case n:
    0 -> "zero"
    n if n > 0 -> "positive"
    _ -> "negative"

say: sign 5
say: sign 0
say: sign -3
```

```text
positive
zero
negative
```

A name starting with a colon, such as `:ok`, is a tag that needs no declaration.
A tag can carry a value, and `case` takes it back out.

```yulang
my render status = case status:
    :ok msg -> "[ok] " + msg
    :err code -> "[err " + code.show + "]"
    :pending -> "..."

say: [render(:ok "hello"), render(:err 404), render :pending]
```

```text
[[ok] hello, [err 404], ...]
```

When a value may be missing, use `opt`. `opt::just` holds a value, and `opt::nil` holds none.

```yulang
my next x = case x:
    opt::just v -> v + 1
    opt::nil -> 0

say: next (opt::just 3)
say: next opt::nil
```

```text
4
0
```

A list pattern matches by length. `[x, ..]` matches a list of one or more elements and binds the first.
Because `[]` and `[x]` alone leave lists of two or more uncovered, finish with `[x, ..]` or `_`.

```yulang
my describe xs = case xs:
    [] -> "empty"
    [x] -> "one: " + x.show
    [x, ..] -> "starts with " + x.show

say: describe []
say: describe [7]
say: describe [1, 2, 3]
```

```text
empty
one: 7
starts with 1
```

## Enums

`enum` declares a type whose values are one of several variants.
A variant can carry several values, or a record.

```yulang
enum shape:
    circle { r: float }
    rect float float

my area s = case s:
    shape::circle { r } -> 3.0 * r * r
    shape::rect w h -> w * h

say: area (shape::circle { r: 1.0 })
say: area (shape::rect 2.0 3.5)
```

```text
3.0
7.0
```

## Structs and methods

`struct` declares a named record type.
Writing a method with `our` inside `with:` lets you call it with `.` on values of that type.
`p` stands for the value the method is called on.

```yulang
struct point { x: int, y: int } with:
    our p.norm2 = p.x * p.x + p.y * p.y

say: point { x: 3, y: 4 } .norm2
```

```text
25
```

A field can hold a list too. Write the list type as `list int`.

```yulang
struct bag { name: str, items: list int } with:
    our b.total = b.items.fold 0 (\acc x -> acc + x)

my b = bag { name: "coins", items: [1, 5, 10] }
say: b.name + ": " + b.total.show
```

```text
coins: 16
```

`derives` provides comparison (`Eq`) and display (`Debug`) automatically.

```yulang
struct point { x: int, y: int } derives Eq, Debug

say: point { x: 1, y: 2 } == point { x: 1, y: 2 }
say: point { x: 1, y: 2 } == point { x: 1, y: 3 }
say: (point { x: 1, y: 2 }).debug
```

```text
true
false
point { x: 1, y: 2 }
```

## Mutable bindings

Bindings are normally immutable. To make a name writable, declare it with `$`.
Read it with `$x`, and write it with `&x = value`.

```yulang
my $total = 0
for x in [1, 2, 3, 4]:
    &total = $total + x
say $total
```

```text
10
```

List elements are updated the same way.

```yulang
my $xs = [2, 3, 4]
&xs[1] = 6
say $xs
```

```text
[2, 6, 4]
```

So are the fields of records and structs.

```yulang
struct point { x: int, y: int } derives Debug

my $p = point { x: 1, y: 2 }
&p.x = 5
say: $p.debug
```

```text
point { x: 5, y: 2 }
```

Internally, a mutable binding is handled as an effect called `var`.
Updates are visible in the types, and the binding cannot be used as a mutable variable outside the scope that declared it.

## Loops and early return

`for x in range:` iterates in order. `0..` is an unbounded range starting at 0.
Inside a block wrapped in `sub:`, `return` leaves the block with a value.

```yulang
my first_square_over limit = sub:
    for x in 0..:
        if x * x > limit: return x
    0

say: first_square_over 50
```

```text
8
```

`return` is not special syntax either. It is one of the operations of an effect called `sub`.

## Where to go next

- [Effects](./effects): declare operations with `act` and receive them with `catch`
- [Roles](./roles): declaring and implementing behavior per type
