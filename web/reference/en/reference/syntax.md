# Indentation and comments

After a line break, indentation tells Yulang whether to continue the current expression or start a new statement.
Use ordinary comments for notes in the code and documentation comments to describe declarations.

## Continue an expression on another line

To continue an expression, indent the next line more deeply than the line where the expression started.
Returning to the original indentation starts a new statement.

```yulang
my total x y = x + y
my price = total
    120
    80
say price
```

```text
200
```

Both `120` and `80` are arguments to `total`.
The line `say price` starts at the same indentation as `my price`, so it forms a separate statement.

## Group statements with `:` and `{ }`

A line break after `:` starts a block of indented statements.
Use `;` to separate statements on the same line.

```yulang
my twice x =
    my y = x + x
    y

say: if true:
    my n = 6
    twice n
else:
    0

say: if true { my n = 6; twice n } else { 0 }
```

```text
12
12
```

Both forms pass the value of the last expression, `twice n`, to `say`.
Braces can also enclose a [record](./types.md) of named fields.
A record with one field needs a trailing comma, as in `{x: 3,}`.

## Add comments with `//` and `/* */`

A line comment starts with `//` and covers the rest of the line.
A comment between `/*` and `*/` can span several lines.
These comments can nest.

```yulang
my hours = 2 // Hours worked
/* Breakdown
   /* Excludes breaks */
   One hour in the morning and one in the afternoon
*/
say: hours * 60
```

```text
120
```

Removing the comments in this example leaves the result unchanged.
A comment between a value and an [operator](./operators.md) counts as whitespace when Yulang determines how tightly the operator binds.

## Document declarations with `--` and `---`

A **documentation comment** describes a declaration, such as a function definition.
Place `--` on the line immediately before the declaration, at the end of its first line, or directly after `=`.
For multiline documentation, place the comment immediately before the declaration.
Put `---` on a line of its own above and below the text.

```yulang
-- Convert minutes to seconds.
pub seconds minutes = minutes * 60

pub hours n = -- Convert hours to minutes.
    n * 60

say: seconds: hours 2
```

```text
7200
```

Notes written with `//` do not appear in the [standard library declaration index](./library.md).
The [lexical specification (in Japanese)](https://github.com/momota1029/yulang/blob/main/spec/01-lexical.md) describes the syntax and placement of documentation comments.
