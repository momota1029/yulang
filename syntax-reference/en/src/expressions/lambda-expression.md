# Lambda expressions

## 1. Authority and scope

This page defines `LambdaExpression` in `syntax-v0`.
The receiver shorthand follows §3.4 of the language specification.
For the arrow form, the accepted syntax, admission, and direct Rowan CST follow WP-10 of the Authoritative parser gap closure addendum dated 2026-11-04 and WP-12 of its second addendum dated 2026-11-07.
See [dynamic operator chains](operator-chain.md) for the body's operator and application rules.
See the [syntax content model](../conventions/syntax-content-model.md), [Rowan CST notation](../conventions/rowan-cst.md), and [recovery `Error` and `Invalid` topology](../conventions/recovery-error-invalid-topology.md) for shared notation and recovery elements.

The page covers the backslash, parameter sequence, exact arrow, body, whole-header admission, and recovery within parameter patterns.
It does not define currying semantics, binding, capture, wildcard meaning, or typing.

## 2. Accepted syntax

```text
LambdaExpression := "\\" LambdaHeaderGap LambdaParameter
                    { LambdaHeaderGap LambdaParameter }
                    LambdaHeaderGap ExactArrow LambdaBody
                  | "\\" "." Identifier { ReceiverTail }

ReceiverTail := FieldTail | CallTail | IndexTail

LambdaBody := OperatorChain | IndentedStatementBlock

LambdaParameter := Identifier | LabelPattern | ReferencePattern | ParenthesizedPattern | RecordPattern
ExactArrow := "->"
```

`LambdaHeaderGap` is empty or existing inline trivia with no logical layout newline.
The arrow form requires at least one parameter. Identifiers, labels such as `'done`, and references such as `&ref` can appear bare.
A record pattern can use its braces directly.
Enclose other patterns in parentheses.

```yuami
\x -> x + 1
\x y -> x + y
\(a, b) -> a
\{x, y} -> x + y
\{x, ..rest} -> x
\x {a, b} (c, d) -> x
\x (just y) -> y
\(x: int) -> x
```

Currying multiple parameters is a semantic rule and does not rewrite the CST into nested lambdas.
Only an explicitly nested source form such as `\x -> \y -> x` has another `LambdaExpression` in its body.

Write the backslash, dot, and identifier together to omit the receiver.
For example, `\.name` stands for the single-parameter lambda `\r -> r.name`.
Adjacent member selections, calls, and indices extend the body.
In `\.add(x).tones[0].step`, the body extends through `step`, and `x` refers to an outer binding.

## 3. Admission and boundaries

At the start of an expression or an ML argument, the parser recognizes `\.` followed immediately by an identifier before selecting an operator.
Expressions inside calls and indices follow the usual rules.
A following operator or space-separated argument falls outside the body.
For example, `\.foo + 1` parses as `(\r -> r.foo) + 1`.

For the arrow form, the parser examines the whole header from source before dynamic operator selection.
It commits to a lambda only when the backslash, one or more admitted parameters, and the exact `->` are all present.
Lookahead balances parentheses for a parenthesized parameter and braces for a record parameter.
It counts nested occurrences of the same delimiters but skips delimiters inside literals, line comments, and nested block comments.
The lookahead does not recursively run the parser or create CST and diagnostics.

If the header has no arrow, has unbalanced parameter delimiters, or contains a parameter outside the admitted forms, the backslash does not become a lambda token.
For example, `\x y`, `\{x, y}`, `\(a, b -> a`, `\{x, y -> x`, `\1 -> x`, `\x.y -> x`, and `\x ->> x` are not lambdas.
Ordinary operator selection and recovery then start at the same position, so a declared `\` operator remains available.
A complete header takes precedence over an operator with the same spelling.

Parameter adjacency follows the existing Pattern rules.
In the complete header `\(a, b)(c) -> a`, the adjacent `(c)` is a `PatternCallTail` of the preceding pattern.
The header therefore has one parenthesized-pattern parameter, not two.

A lambda is admitted both at expression NUD sites and where leading trivia can start an ML argument.
Thus both `f (\x y -> x)` and `f \x y -> x` are accepted.

A newline after `->` followed by deeper indentation starts a statement block.
In this example, the body contains the binding of `y` and the expression `y * 2`.
The indentation returns to the outer level before `step 3`, so the call falls outside the body.

```yuami
my step = \x ->
    my y = x + 1
    y * 2
step 3
```

When the body starts on the same line as `->`, the parser reads an `OperatorChain` with `MlMode::All`.
It stops at a caller comma, closing delimiter, qualifying newline, or fence.

## 4. Direct Rowan CST

`LambdaExpression` is a direct child of `OperatorChain`.
In the shorthand form its children are `Backslash`, a zero-width `Identifier`, and the body `OperatorChain`.
The body starts with an `IdentifierExpression` containing a zero-width `Identifier`.
The two tokens represent the implicit parameter and its use.

In the arrow form the children occur in source order as `Backslash`, the parameters, `Arrow`, and the body.
The body is an `OperatorChain` for an inline expression or an `IndentedStatementBlock` for an indented sequence.
Trivia remains in the same source order.

A bare ordinary identifier is a direct `Identifier` token. A bare label or reference is a `Pattern` node containing a `SigilIdentifier` token.
A parenthesized parameter is a direct `Pattern` node containing `ParenthesizedPattern`.
A record parameter is also a direct `Pattern` node containing the existing `RecordPattern`.
A spread uses the existing `RecordPatternSpreadItem` within that `RecordPattern`.
There is no extra parameter-sequence wrapper and no synthetic lambda for currying.

```xml
<LambdaExpression>
  <Backslash text="\\" />
  <Identifier text="x" />
  <Whitespace text=" " />
  <Pattern>
    <ParenthesizedPattern>
      <LParen text="(" />
      <Pattern>...</Pattern>
      <RParen text=")" />
    </ParenthesizedPattern>
  </Pattern>
  <Whitespace text=" " />
  <Arrow text="->" />
  <OperatorChain>...</OperatorChain>
</LambdaExpression>
```

## 5. Recovery CST

After a complete header commits, the ordinary Pattern parser reads each parenthesized or record parameter.
Its local comma, missing-item, foreign-close, and type-annotation recovery therefore follow the [pattern forms](../patterns/pattern-core.md).
For example, the trailing comma in `\(a,) -> a` is accepted, while `\(,) x -> x` has `Missing` inside its parameter `Pattern`.

The bodyless form `\x ->` has a complete header.
It retains `Backslash`, the parameter, and `Arrow`, then places a zero-width `Missing` in the body's mandatory operand slot.
In contrast, an input that fails header admission creates no `LambdaExpression` and starts no lambda-specific recovery.

## 6. Composition

[Patterns](../patterns/index.md) define syntax and recovery within a parameter.
[Dynamic operator chains](operator-chain.md) define operators, ML applications, and fixed tails in the body and after the lambda.

