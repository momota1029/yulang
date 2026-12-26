# Optional values and errors

`opt` represents the presence or absence of a value.
`result` can also explain why an operation failed.
To stop at the point of failure and let the caller decide what to do, declare an `error` and raise it with `fail`.

## Match `just` and `nil` in an `opt`

An `opt 'a` is either `just x`, where `x` has type `'a`, or `nil`, which means there is no value.
On a `str`, `to_int` returns `just` when it can parse a decimal integer.
A `case` expression lets the program distinguish the input `"0"` from a failed parse.

```yulang
my label(s: str) = case s.to_int:
    just n -> "%{n} items"
    nil -> "unknown"

say: label "0"
say: label "?"
```

```text
0 items
unknown
```

The same pattern handles `nil` when [reading the first element of a list that might be empty](./collections.md).

## Match `ok` and `err` in a `result`

For a `result int str`, `ok` holds an integer on success and `err` holds a string on failure.
Both are ordinary return values that a `case` expression can unpack.

```yulang
my count(s: str): result int str = case s.to_int:
    just n -> ok n
    nil -> err "expected an integer"

case count "two":
    ok n -> say n
    err why -> say why
```

```text
expected an integer
```

By default, the types `opt` and `result` and the constructors `just`, `nil`, `ok`, and `err` are in scope without a `use` declaration.

## Chain results with `map`, `and_then`, and `unwrap_or`

`r.map f` applies `f` to the success value and wraps the result in `ok`.
If `f` itself returns a `result`, use `r.and_then f` to get that result directly.
When `r` is an `err`, both methods pass the error through without calling `f`.

```yulang
my positive n = if n > 0: ok n else: err "expected a positive number"
my twice n = n * 2
my good = ok 3
my bad = ok 0

say: good.map twice
say: good.and_then positive
my checked = bad.and_then positive
say: checked.map twice
say: checked.unwrap_or 1
```

```text
ok 6
ok 3
err "expected a positive number"
1
```

`r.unwrap_or fallback` returns the value inside `ok` on success and `fallback` on failure.
To use the reason for a failure, match `err` with `case`.

## Raise an `error` with `fail` and recover with `catch`

An `error` declaration specifies the kinds of failure and the type of value each carries.
For example, `my e = input_err::invalid "four"` creates an error value and binds it to `e`.
To raise that error as an [effect](./effects.md), write `fail e` or `e.throw`.

```yulang
error input_err:
    invalid str

my read_count(s: str) = case s.to_int:
    just n -> n
    nil -> fail input_err::invalid s

my describe s = catch read_count s:
    input_err::invalid raw, _ -> "Invalid input %{raw}"
    n -> "%{n} items"

say: describe "4"
say: describe "four"
```

```text
4 items
Invalid input four
```

In `catch`, name the error to handle.
The `, _` discards the rest of the interrupted computation.
The final arm, `n ->`, receives the value when the computation returns normally.

## Convert an error to a `result` with `wrap`

Each `error` declaration provides a `wrap` function that converts errors to results.
If `expr` returns normally, `input_err::wrap: expr` puts its return value in `ok`.
If it raises an `input_err`, `wrap` puts that error in `err`.

```yulang
error input_err:
    negative int

my read_count n = if n < 0: (input_err::negative n).throw else: n

my value n = input_err::wrap: read_count n
say: value 3
say: value(-2)
```

```text
ok 3
err(negative -2)
```

`input_err::wrap` catches only `input_err` in this example.
Out-of-bounds list access and integer division by zero abort the program.
`wrap` cannot turn those failures into a `result`.

## Combine errors with `from` and `up`

Declaring `input from input_err` inside `app_err` lets `app_err::up` rethrow an `input_err` as an `app_err`.
The `app_err::input` variant holds the original error value so the caller can inspect the cause.

```yulang
error input_err:
    invalid str

error app_err:
    input from input_err

my require_int(s: str) = case s.to_int:
    just n -> n
    nil -> fail input_err::invalid s

my run s = catch (app_err::up: require_int s):
    app_err::input e, _ -> e.show
    n -> "%{n}"

say: run "23"
say: run "bad"
say: app_err::wrap: require_int "bad"
```

```text
23
invalid "bad"
err input(invalid "bad")
```

The last call can omit `up`.
`app_err::wrap` also catches `input_err` through the `from` declaration, wraps it in `app_err`, and returns it in `err`.

See the [specification for `error` declarations (in Japanese)](https://github.com/momota1029/yulang/blob/main/spec/05-effects.md).
