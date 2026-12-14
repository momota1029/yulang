# Parser gap closure, part 2: three forms found by the syntax-guide example check

Status: Authoritative

Drafted-by: primary (Claude), from `syntax_guide_check` over `syntax-guide/ja/src/` and a read of `crates/yu-syntax/src/expression/lambda.rs`

Reviewed-by: none yet. Each work package is reviewed independently before it lands.

Approved-by: user, 2026-11-07 (decision to fix the three gaps; the three answers in §1)

Extends: `2026-11-04-parser-gap-closure-addendum.md` (same common rules, §2 there, apply unchanged).

Scope: grammar and CST for three forms (WP-12 to WP-14, WP-16, WP-17) and one recovery rule (WP-18) and one layout boundary (WP-15) that `spec/` promises and the parser rejects. Recorded in `spec/parser-gaps.md` on 2026-11-07. This memo changes no semantics, name resolution or HIR. The meaning of each form is in `spec/03-expressions.md` (3.1, 3.4, 3.7).

## 1. User decisions (fixed)

1. A brace item that is only a spread (`{..rest}`, no name, no comma) is a **record**, not a block. Reason: a spread has no meaning as a statement. The CST does not distinguish record from block, so this fixes the reading in `spec/03-expressions.md` 3.1 and is not visible in the CST.
2. The spread item inside braces is a new kind, **`RecordExpressionSpreadItem`**, appended at the end of `SyntaxKind` (append-only), paired with `ListExpressionSpreadItem`.
3. `case:` without a scrutinee has **no `CaseScrutinee` node**: `CaseExpression("case" CaseBlock(":" ...))`. The absence of the node is the signal.

## 2. Common rules

Those of §2 of the earlier addendum apply. In particular: append-only `SyntaxKind`; a new NUD or admission change reaches both the scanner and the dispatch; protected expected values change only where this memo names the pin and its reason; every package ends with fixtures in `crates/yu-syntax/src/tests/`, the `syntax-reference/{ja,en}/src/` page updated, its `spec/parser-gaps.md` row removed, and `cargo test -p yu-syntax` green; a decision not written here means stop and report.

Also each package must make the corresponding block in `syntax-guide/ja/src/expressions.md` pass `syntax_guide_check` and remove the "current parser cannot read this" note from that page and from `syntax-guide/ja/src/checking.md`.

## 3. Packages

### WP-12 record parameter of a lambda

`\{x, y} -> x + y`. A lambda parameter may begin with `{`, and the parameter is a record pattern.
CST: unchanged shapes. The parameter is a direct `Pattern` child holding `RecordPattern(...)`, exactly as `\(a, b)` holds `Pattern(ParenthesizedPattern(...))`. No new kind.
Admission: `scan_lambda_backslash` balances braces over source text (skipping literals and comments, as it does for parentheses) and admits the lambda only when the whole header ends with the exact arrow. If it does not match, no lambda node is made, as before.
Pins that may change: any test that pins `\{...} ->` as a non-lambda header. Name each such test and its reason.
Out of scope: refutable record parameters are a semantic error (spec 3.4), not a parse error; the parser reads the pattern.

### WP-13 spread item in a brace expression

Amendment approved by the user on 2026-12-14 ([§3.1](../../spec/03-expressions.md)).
An operand-starting brace admits at most one direct spread. Each further
marker is an error at the two bytes of `..`, even with explicit fields.
Retain the item node and the ordinary RHS and separator recovery. Count
items in one brace sequence, including retries. Nested braces start fresh.
List expressions, projection tails and patterns retain their own grammar.
The two-spread CST and range fixtures now use separate braces. The missing
separator fixture keeps its gap diagnostic and gains a marker error.

`{x: 1, ..rest}`, `{..rest, x: 1}`, `{x, ..rest}`, `{..rest}`.
CST: inside the existing brace expression, an item that starts with `..` is `RecordExpressionSpreadItem(".." OperatorChain(...))`, built like `ListExpressionSpreadItem`. The brace node kind is unchanged.
The `..` at an item start is a spread, never an operator, in the same way as inside a list. Std's `..` (range, suffix) keeps its meaning elsewhere, including inside the spread's own expression: `{..(1..3)}` is a spread of a range expression.
Recovery follows the existing delimited-sequence authority, as WP-7 did.
Pins that may change: any test that pins `..` inside braces as an error. Name each such test and its reason.

### WP-14 `case:` without a scrutinee

`case:` followed by arms. `CaseExpression("case" CaseBlock(":" CaseArm ...))`; no `CaseScrutinee`.
Admission: after `case`, a `:` that follows immediately (or after layout trivia) with no scrutinee expression opens the arms. `case n:` keeps its exact CST. A missing scrutinee with no `:` after it (for example `case` alone, or `case` followed by an arm) stays a recovery case, as today.
Pins that may change: tests that pin `case:` as `CaseScrutinee` with a `Missing`. Name each and its reason. This memo does not extend the form to `catch:` (spec marks that as open).

### WP-15 an arm whose pattern starts with a signed integer

Found on 2026-11-07 by the syntax-guide example check. `case n:` with a first arm followed by a second arm whose pattern is a negative integer (or a range starting with one) fails:

```yulang
case n:
    0 -> 1
    -1 -> 2
```

The second line is read as a continuation of the first arm's body (`1 - 1 -> 2`) and recovery follows (`RawError ">"`). The same pattern as the FIRST arm parses (`-1 -> 2`, `-1..5 -> 2`, `..-1 -> 2`, `-1 | 1 -> 2`), and `(-1) -> 2` parses as a later arm. A statement line `-1` at the same indentation as the previous statement already starts a new statement. So only a later arm that starts with an adjacent `-` and an integer is wrong.
Rule (not a new decision): `spec/01-lexical.md` 1.3 — a line at the same indentation as the block's baseline starts a new item, never a continuation. An arm line is a new arm even when its first token could also be an infix operator. A continuation needs a deeper indentation, as everywhere else.
Out of scope (correct as they are): `+1 -> 2` and `- 1 -> 2` are not patterns. `spec/03b-patterns.md` 3b.1 allows a negative integer only with the `-` adjacent to the integer, and defines no `+` form. They are syntax errors as a first arm and as a later arm; keep them errors. Do not add pattern admission for them.
CST: unchanged (`CaseArm(Pattern(...) "->" ...)`, the pattern holding the signed literal or range as it does for a first arm).
Scope: `case` arms first. Check the same position for `catch` arms and for any other arm-list owner that shares the arm-boundary logic; fix them together only if one shared boundary check is the cause, otherwise stop and report. The worker's first report located the shared check in `expression/operator_chain.rs` (~line 647, currently limited to range starts); extend it to an adjacent `-` followed by an integer in the arm-start position.
Pins that may change: any test that pins a same-indentation line beginning with an adjacent `-` and an integer as a continuation of an arm body. Name each and its reason. A deeper-indented `- x` continuation line must keep continuing (`1\n        - 2` as a body).

### WP-16 `catch:` without a target

Decision (user, 2026-11-07): `catch:` with no target is a one-argument function, `\a -> catch a:`, like `case:` (WP-14). Recorded in `spec/03-expressions.md` 3.7. Today `catch:` fails with a `Missing` inside `CatchScrutinee`.
```yulang
my h = catch:
    flip::coin(), k -> k true
    v -> v
```
CST (by analogy with the user's decision 3 in §1, for review): no `CatchScrutinee` node. `CatchExpression("catch" <the arm-block node used by `catch a:`>(":" arms ...))`. Use whatever block node `catch a:` already builds; do not add a kind.
Admission: as WP-14, only for `catch` followed directly (same line) by `:`; `catch a:` keeps its exact CST; a missing target with no `:` stays a recovery case; `case:` is unchanged. The inline form `catch: v -> v` follows `case: 0 -> 1` if that works for `case`.
Contexts to cover: after `=` in a `my` binding, as a pipeline target (`x | catch:` followed by indented arms), inside parentheses, nested in an arm.
Pins that may change: tests that pin `catch:` as `CatchScrutinee` with a `Missing`. WP-14 added fixtures stating that `catch:` keeps its old CST; those fixtures change, and each must be named with its reason in the report.
Out of scope: the meaning of `x | catch:` (spec E7), arms with several arguments.

### WP-17 `where` under an `act` operation signature

Found on 2026-11-07 by the syntax-guide example check. `spec/05-effects.md` 5.1 (confirmed 2026-11-05): "an `act` operation's signature can have a `where` written below the signature".
```yulang
act ref_update 'a:
    our log: 'b -> ()
        where 'b: Display
```
Today every variant fails (`RawError ": Display"` at the colon after `'b`): the line is read as an ordinary expression (`where 'b`) followed by a colon application, because the operation member has no `where` admission. A `where` clause on a `my` binding (spec 6.3) already parses, so a `WhereClause` node exists.
CST (by analogy with the existing binding `where`, for review): reuse the existing `WhereClause` node; no new kind. It becomes the last child of the node that holds the operation signature, after the signature type, with its own layout (a deeper-indented line below the signature). Use whatever node and trivia ownership the binding/role/impl `where` already uses; do not invent a second shape.
Scope: the `where` below an operation signature inside `act` (indented, own line). The same-line form (`our log: 'b -> () where 'b: Display`) follows whatever the binding `where` does on one line; do not add a form the binding `where` lacks. A `where` below a `role` method signature is NOT promised by the spec (a `role` body `where` is inherited by its methods, spec 6.3) and is out of scope: report what it does today, do not change it.
A nested-block `where` must keep building no `WhereClause` (see the contract in the WP-5 result of the 2026-11-04 addendum: `nested_statement_blocks_do_not_enable_declaration_where_prefixes`). Pins that may change: tests that pin an operation signature followed by an indented `where` line as a recovery case. Name each and its reason.

### WP-18 language-server-friendly recovery for an unclosed delimiter

Decision (user, 2026-11-07): the parser's recovery has so far aimed at totality (always return a tree). It should also recover the way a language server needs. First target: an unclosed `(`, `[` or `{` must not swallow the statements after it. The user chose the rule below (option "apply the rule only to unmatched openers").
Observation (`notes/ideas/2026-11-07-error-tolerance-status.md`): with `my a = (1 +` followed by `my b = 2`, `my c = ...`, the later lines become items inside `a`'s parenthesis and only one `BindingStatement` is built.

**Phase 1 — measure, change nothing.** Build a deterministic mutation harness (an `examples/` binary of `yu-syntax`, same style as `syntax_guide_check`). Corpus: every valid ```yulang block in `syntax-guide/ja/src/` and `spec/`, the cases under `tests/contracts/phase2-parser/`, and `web/playground/examples/`. Mutations, applied one at a time at every eligible position (exhaustive, no randomness): delete one closing delimiter; insert one opening delimiter; truncate the file in the middle of a line. Metric per mutation: the fraction of top-level statements AFTER the edit point whose CST (kind and text) equals the original's; also report the count of mutations where more than half of the later statements are lost. Report a baseline table per mutation type. This phase must not change parser behaviour.

**Phase 2 — the rule.** A pre-pass matches delimiters with a stack over the source text, skipping string literals, comments, doc comments, `~"..."`/`rule` literals and Yumark fences with the SAME skipping logic the lexer already uses (for example the one behind `lambda_pattern_group_suffix`; do not write a second scanner). A closer that does not match the top searches down the stack for its kind and pops up to it, marking the skipped openers unmatched; a closer with no opener is ignored. An opener left on the stack is UNMATCHED. Valid code has no unmatched opener, so valid code is untouched by construction.
While parsing inside the delimiter of an UNMATCHED opener only: a line whose first token is a declaration keyword (`my`, `our`, `pub`, `use`, `mod`, `struct`, `enum`, `type`, `act`, `role`, `impl`, `cast`, `error`, and any other keyword that can only start a declaration — take the list from the declaration dispatch, do not invent one) AND whose indentation is less than or equal to the indentation of the line on which the enclosing statement starts closes every unmatched delimiter opened inside that statement: emit the existing `Missing` for each missing closer and resume at statement level with that line as the next statement. Matched delimiters are never closed early.
CST: no new `SyntaxKind`. The `Missing` is placed as existing brace/paren recovery places it (start of the pending leading trivia, as in WP-13's note). Diagnostics change only where this rule fires.
Acceptance: (1) every existing test passes unchanged; (2) for every valid file in the corpus, the CST is byte-identical before and after (assert it); (3) the harness shows the "delete one closing delimiter" metric improved, with no mutation type worse than baseline; (4) fixtures name the contract: the example in this section, a nested case, an unmatched opener inside a matched one, a stray closer, a string/comment containing delimiters, a valid `{` block with a column-0 `my` inside (must be unchanged).
Out of scope: indentation-only closing without a keyword, type-inference recovery, completion probes. If the metric shows a mutation type where this rule is not enough, report the numbers and the case; do not widen the rule locally.

## 4. Order

WP-12, WP-13, WP-14 and WP-15 are independent. Only WP-13 touches `syntax_kind.rs`. WP-15 was added after WP-12 to WP-14 had landed. Land them as separate commits.

## 5. Verification

For each package: the focused tests for the owning module, then `cargo test -p yu-syntax` once on the settled change, `cargo fmt --check`, and `cargo run --offline -p yu-syntax --example syntax_guide_check -- syntax-guide/ja/src/` (the gap's block must be `ok`; exit code 0). Report exact commands, results, and every changed pin.
