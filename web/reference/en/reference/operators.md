# Operators and whitespace

Spaces around an operator can change how Yuami groups an expression.
[`std::prelude`](https://github.com/momota1029/yuami/blob/main/lib/std/prelude.yu) defines the standard operators.

## Whitespace and precedence

An infix operator with no space on either side binds more tightly than one separated from its operands by whitespace.
A space on just one side has the same effect as spaces on both sides.

```yuami
say: 1 + 2 * 3 + 4
say: 1+2 * 3+4
say: (1 + 2) * (3 + 4)
```

```text
11
21
21
```

On the first line, Yuami evaluates `2 * 3` before either addition.
The second line groups `1+2` and `3+4` separately.
Line breaks and comments count as whitespace, so use parentheses as in the third expression to preserve the grouping across lines.

## Standard operators by binding power

When operators have the same spacing, Yuami compares their **binding power**, or how tightly each operator binds to the expressions on its left and right.
The table lists common standard operators from strongest to weakest.

| Operator | Purpose | Example |
| --- | --- | --- |
| `not`, prefix `-` | Logical negation, sign reversal | `not false`, `-3` |
| `*`, `/` | Multiplication, division | `6 * 7` |
| `+`, infix `-` | Addition, concatenation, subtraction | `"a" + "b"` |
| `..`, `..<` | Ranges with an inclusive or exclusive endpoint | `1..3`, `1..<4` |
| `==`, `!=`, `<`, `>`, `<=`, `>=` | Equality and order comparisons | `x != 0` |
| `and` | Logical AND | `a and b` |
| `or` | Logical OR | `a or b` |
| `\|` | Pass the left operand to the function on the right | `3 \| f` |

`+` calls `.add` on the left operand.
[Roles and methods](./roles.md) determine which implementation to use for a given type.
The suffix form of `..` omits the endpoint, as in `1..`.

## Test equality with `==` and `!=`

`x == y` returns `true` when the values are equal.
`x != y` returns the same result as `not (x == y)`.
Both operators evaluate the left operand first and the right operand second, once each.

This loop prints only values that differ from 4.

```yuami
my xs = [4, 2, 4]
for x in xs:
    say x if x != 4
say: 2 + 2 == 4
say: 2 + 2 != 4
say: 2 <= 2 and 2 < 3
```

```text
2
true
false
true
```

Use `<=` (less than or equal to) and `>=` (greater than or equal to) to include the boundary.
Join two comparisons with `and` to check that both hold, as in the last line.

## Short-circuit evaluation of `and` and `or`

`and` skips the right operand if the left operand is `false`.
`or` skips the right operand if the left operand is `true`.

```yuami
my check() =
    say "checked"
    true

say: false and check()
say: true or check()
say: true and check()
```

```text
false
true
checked
true
```

Only the last expression calls `check()`.

## Operator declarations with `infix` and `like`

`my infix (name) like (operator) = function` gives a new infix operator the left and right binding powers of an existing one.
Place the declaration at the start of the file.

```yuami
my infix (plus) like (+) = \x -> \y -> x + y
say: 2 plus 3 * 4
```

```text
14
```

The right side of `=` defines the calculation that `plus` performs.
The compiler reports an error if a `like` reference has no target or if the references form a cycle.
Use `prefix` for prefix operators, `suffix` for suffix operators, and `nullfix` for names that stand alone.

See [Functions and calls](./functions.md) and the [specification for tokens and operators (in Japanese)](https://github.com/momota1029/yuami/blob/main/spec/01-lexical.md).
