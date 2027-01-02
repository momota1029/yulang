# Control flow and references

Use `if` to choose a value, `for` to process elements in order, and `sub:` with `return` to return a value early.

## Choose a value with `if`

`if` and `elsif` test conditions of type `bool` in order.
The expression returns the value of the first branch whose condition is `true`, or the value of the `else` branch if no condition holds.

```yuami
my sign n =
    if n < 0: "negative"
    elsif n == 0: "zero"
    else: "positive"
say: sign 0
say: if 3 < 5: 3
say: if 7 < 5: 7
```

```text
zero
just 3
nil
```

Without `else`, the result has type [`opt`](./errors.md).
If the condition holds, Yuami wraps the value in `just`.
Otherwise, the result is `nil`.
The postfix form `expression if condition` gives the same result and cannot take an `else` branch.
In `say: n if ready`, the condition applies to the entire call to `say`.
Write `say(n if ready)` to print the `opt` value.

## Iterate over ranges and lists with `for`

`for x in xs:` binds `x` to each element of `xs` in turn.
The range operator `..` includes the endpoint and `..<` excludes it.

```yuami
for n in 1..3:
    say n
for n in 1..<3:
    say n
```

```text
1
2
3
1
2
```

The value of `for` itself is `()`.
In addition to ranges and lists, `for` accepts values that implement the [`Fold` role](./roles.md).
Use [`map`](./collections.md) to collect the results of each iteration.

## Control a loop with `next`, `last`, and `redo`

| Operation | Where execution resumes |
| --- | --- |
| `next` | At the next element |
| `last` | Immediately after the loop |
| `redo` | At the start of the loop body for the same element |

The range `0..` has no upper bound.
This loop skips 2 and stops when it reaches 4.

```yuami
for n in 0..:
    next if n == 2
    last if n == 4
    say n
```

```text
0
1
3
```

Output and updates made before `redo` remain in effect.
This loop processes its only element twice.

```yuami
my $count = 0
for x in [5]:
    &count += 1
    say x
    redo if $count < 2
```

```text
5
5
```

On the second pass, `$count` reaches 2, so the loop ends without another `redo`.

## Return early with `sub:` and `return`

`return x` exits the nearest `sub:` enclosing the running computation and makes `x` its result.
The `last` operation exits a loop without taking a value.
To return a value found during a search, wrap the `for` loop in `sub:`.

```yuami
my first_over limit xs = sub:
    for x in xs:
        if x > limit: return just x
    nil
say: first_over 5 [2, 8, 6]
say: first_over 9 [2, 8, 6]
```

```text
just 8
nil
```

Function and lambda definitions do not introduce an implicit `sub:`.
A `return` inside a function can therefore reach a `sub:` in its caller.
See [Effects and search](./effects.md) for how callers handle operations.

## Read with `$x` and update with `&x`

`my $x = initial` creates a **reference** whose value can change.
`$x` reads the current value and `&x = expression` stores the result of the expression.
A name bound with `my x = initial` does not support `$x` or `&x`.

```yuami
my $total = 0
for price in [120, 80, 50]:
    &total += price
say $total
&total = 0
say $total
```

```text
250
0
```

`&total += price` reads `$total`, adds `price`, and writes the result back.
The forms `-=`, `*=`, and `/=` use the corresponding [operators](./operators.md).

## Choose between a value and a reference with `$` and `&`

A **sigil** is a symbol at the start of a name.
Write `$` or `&` directly before the name.

| Form | Meaning |
| --- | --- |
| `my $count = 4` | Create a reference with an initial value of 4. |
| `my saved = $count` | Bind the current value to `saved`. |
| `my &other = &count` | Give the same reference another name, `other`. |
| `my bump &r = &r += 1` | Define a function that takes a reference and increments its value. |

Here `bump` updates `count` through `other`.

```yuami
my $count = 4
my saved = $count
my &other = &count
my bump &r = &r += 1
bump &other
say saved
say $count
say $other
```

```text
4
5
5
```

`saved` keeps the value it had when you read the reference.
Calling `bump $count` passes an integer, which fails because `bump` expects a reference.
Use `bump &count` to let the function update the value.

## Update one field with `&p.x`

`&p.x = value` changes only the existing required field `x` of a [record or struct](./types.md).
It cannot add a new field.

```yuami
my $p = { x: 1, y: 2 }
my before = $p
&p.x = 5
say before.x
say $p.x
say $p.y
```

```text
1
5
2
```

The value read earlier into `before` stays unchanged.
