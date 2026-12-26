# Effects and search

An **effect** describes operations a computation can request from the surrounding code.
For example, `each` requests a choice and `say` requests output.
The code that handles each request determines how to carry it out.

## Filter choices with `each` and `guard`

`each xs` chooses one element from `xs`.
`guard: condition` stops the current branch if the condition is false.
Append `.list` to a computation to collect the values from all surviving branches.

```yulang
say: {
    my x = each [1, 2, 3]
    my y = each [1, 2, 3]
    guard: x < y
    (x, y)
}.list
```

```text
[(1, 2), (1, 3), (2, 3)]
```

The list keeps duplicates.
If no pair satisfies the condition, the result is `[]`.
To process each element of a list once, use [`for`](./control.md).

## Take the first answer with `.once`

`.once` stops the search as soon as it finds an answer and returns it as an [`opt`](./errors.md).
If the search finishes without an answer, the result is `nil`.

```yulang
my above xs = {
    my n = each xs
    guard: n > 5
    n
}.once

say: above 1..
say: above [1, 2]
```

```text
just 6
nil
```

The range `1..` has no upper bound.
A search over this range runs forever unless it finds a match.
Collecting every answer with `.list` before taking the first would also run forever here.

## Test conditions with `any` and `all`

In an `if` condition, `any` is true when at least one element passes the test.
`all` is true when every element passes.

```yulang
my scores = [85, 50, 90]
say: if any scores < 60: "Retake needed" else: "No retakes"
say: if all scores > 40: "All scores above 40" else: "Some scores at or below 40"
```

```text
Retake needed
All scores above 40
```

The first condition holds because `50` is less than 60.
The second compares each of the three scores with 40.

## Declare operations with `act` and handle them with `catch`

`act` groups operations by declaring their names and types.
`catch` creates a **handler** that responds to operations raised by a computation.
The **continuation**, called `k` here, represents the rest of the computation after the operation call.

```yulang
act price:
    our unit: () -> int

pub bill() = price::unit() + price::unit()

pub fixed(action: [price] _) = catch action:
    price::unit(), k -> fixed(k 120)
    value -> value

say: fixed: bill()
```

```text
240
```

`k 120` resumes the computation as if `unit()` had returned 120.
The continuation excludes the current `catch`.
Wrapping `k 120` in `fixed` again handles the second call to `unit()` the same way.
When the computation finishes normally, `value -> value` returns its result.

## Read `[price]` and `'r` in function types

Running [`yulang check --types`](./cli.md) on the previous example shows which effects the functions use.
The part of a type inside square brackets is the **effect row**.

```text
bill: () -> [price] int
fixed: 'a [price, 'r] -> ['r] 'a
```

`bill` takes `()` and may request a `price` operation before returning an `int`.
The parameter annotation `[price] _` lets `fixed` handle the `price` operations of the computation it receives.
Any other effects, represented by `'r`, remain in the return type.
The underscore `_` leaves the value type to inference.

## Control branching by resuming a continuation

A handler can end a branch by skipping the continuation or resume it several times with different values.

```yulang
act choice:
    our pick: () -> bool

my both(action: [choice] _) = catch action:
    choice::pick(), k -> both(k true) + both(k false)
    value -> [value]

say: both: if choice::pick(): "heads" else: "tails"
```

```text
[heads, tails]
```

`both` resumes once with `true` and once with `false`, then concatenates the two lists.
See [error handling](./errors.md) for an example of returning a different value without resuming.
The [effects specification (in Japanese)](https://github.com/momota1029/yulang/blob/main/spec/05-effects.md) explains which operations a handler can catch.

## Why `[box]` remains when you pass a function

Declare two operations, `get` and `peek`, in `box`. Pass a function called `read` that requests only `get`.
The inner `catch` returns 1 if it handles `get`. The outer one returns 9 if the request reaches it.

```yulang
act box:
    our get: () -> int
    our peek: () -> int

pub on_get(f: () -> [box] _) = catch f():
    box::get(), k -> 1
    x -> x

pub on_peek(f: () -> [box] _) = catch f():
    box::peek(), k -> 1
    x -> x

pub read() = box::get()
pub hit() = on_get read
pub miss() = on_peek read

my outer(n: int, f: () -> [box] _) = catch f():
    box::get(), k -> n
    box::peek(), k -> 2
    x -> x

say: outer 9 hit
say: outer 9 miss
```

```text
1
9
```

In `hit`, `on_get` handles `get`. In `miss`, `on_peek` lets `get` through to `outer`.
Save the example as `main.yu` and compare the two types with [`yulang check --types main.yu`](./cli.md).

```text
hit: () -> [box] int
miss: () -> [box] int
```

Both types still include `[box]`. The parameter type `() -> [box] _` allows `f` to request either operation in `box`.
To remove `box` from the result row, the handler must cover both `get` and `peek` on every path from `f()` to the result.
`outer` handles both, so no `box` request escapes it.

When you write an operation directly, as in `catch box::get()`, or handle a computation argument itself, Yulang checks which operations remain individually.
See the [effect specification in Japanese](https://github.com/momota1029/yulang/blob/main/spec/05-effects.md) for details.
