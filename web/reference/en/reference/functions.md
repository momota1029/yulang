# Functions and calls

Functions take one argument at a time.
A call can supply several arguments in sequence or pass a whole expression as one argument.

## Name values and functions with `my`

`my x = expression` binds the value of the expression to `x`.
`my f x = expression` defines a function `f` that takes `x` as its argument.
A function with parameters can call itself recursively on the right of `=`.

```yulang
my price = 120
my cost count = price * count
say: cost 3
```

```text
360
```

If you add `my price = price + 10` after this code, the right side reads the previous value of `price`.
The new binding has the value 130.
Use a [mutable reference](./control.md) to update a value or [`our` and `pub`](./modules.md) to expose a name.

## Pass arguments with `f x y` and `f(x, y)`

`f x y` passes `x` to `f` and then passes `y` to the resulting function.
For ordinary positional arguments, `f(x, y)` works too.
With a space before `(`, the call `f (x, y)` passes a single tuple, `(x, y)`.

```yulang
my add x y = x + y
my total (x, y) = x + y
say: add 2 3
say: add(2, 3)
say: total (2, 3)
```

```text
5
5
5
```

The [parameter types](./types.md) of `add` and `total` differ.
The call `f()` passes one argument, `()`.
The name `f` alone refers to the function itself.

## Group the last argument with `:`

`f: x + y` passes the sum to `f`.
In `f x + y`, Yulang evaluates `f x` first and then adds `y`.
To group several statements into a block, start a new line after `:` and indent the statements.
The last expression gives the block its value.

```yulang
my double n = n * 2
say: double 3 + 4
say: double: 3 + 4
say: double:
    my count = 3
    count + 4
```

```text
10
14
14
```

## Pass functions with lambdas and partial application

A **lambda** is an unnamed function written as `\x -> expression`.
Supplying only the first argument to a function that takes several arguments returns a function that accepts the rest.
This is **partial application**.

```yulang
my twice f x = f:f x
my add x y = x + y
my add3 = add 3
say: twice add3 10
say: twice (\n -> n * 2) 10
```

```text
16
40
```

`twice` calls `f` on the input and calls `f` again on the result.
With `add3`, the value goes from 10 to 13 to 16.
The lambda doubles 10 to 20 and then doubles 20 to 40.

## Chain expressions in a pipeline with `|`

`x | f` means `f x`.
If the right side already supplies arguments, the value on the left becomes the last argument.
For example, `20 | subtract 3` means `subtract 3 20`.

```yulang
my subtract amount x = x - amount
my double x = x * 2
20 | subtract 3 | double | say
```

```text
34
```

`==` binds more tightly than `|`.
To compare the result of a pipeline, write `(20 | subtract 3) == 17`.
See [Operators](./operators.md) for other precedence rules.

## Supply named arguments with `f(name = value)`

A call written as `f(...)` groups the named arguments into one [record](./types.md) and passes it before the positional arguments.
In a function definition, `{rate = 2}` sets the default value of `rate` to 2 if the field is absent.

```yulang
my scale {rate = 2} x = rate * x
my triple = scale(rate = 3)
say: scale(5)
say: scale(5, rate = 4)
say: triple 5
```

```text
10
20
15
```

The first parameter of `scale` is a record whose fields are all optional.
Since the first positional argument in `scale(5)` is an integer, Yulang inserts `{}` before it.
Space-separated calls and pipelines do not insert this record.
To use the default in those forms, write `scale {} 5` or `5 | scale {}`.
