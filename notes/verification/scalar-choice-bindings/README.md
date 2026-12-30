# Binding a total choice of scalar patterns

A pattern in a function argument, lambda or value binding must be
irrefutable for its input type (§3.4, §3b.5). The following function accepts
each integer, since its two inclusive ranges cover all integers:

```yuami
pub f((..0 | 1.. as x):int) = x
say f(-2)
say f(2)
```

Its type is `int -> int`, and it prints `-2` and `2`. A Boolean input
annotated `bool` admits the choice `true | false`; each alternative can bind
the entire value using `as`. The same pattern grammar applies to `my`.

A total whole-input choice with a resolved `int` or `bool` annotation,
ordinary pure scalar tests and identical distinct names introduces one
input, not one input for each alternative. The scalar coverage sweep
checks every branch, including those that never match. Its lexical
decision is retained at the exact source pattern. Both the ordinary
checker and its runtime bind the names to one checked value or port; CPS
uses that checked source decision instead of trying to reconstruct it
from spelling or generating a possible fallthrough. The subject is
evaluated once, even if there are no names or several names. An apparent
builtin spelling shadowed by a nominal declaration or opened
constructor is not a certificate; nor is a branch-local annotation.
A gap, a wrong literal domain, or incompatible binding sets remains an
error. In a Boolean choice, the plain `true` and `false` tests are not
names introduced by the pattern, including when two formals have such
choices.

The relevant resolved kernel is
`Fresh.IntegerCoverage.exact_coverage` (the integer sweep accepts precisely
the exhaustive unguarded interval union) and `Fresh.PatternChoice.shared`
(the first matching branch with whole-subject bindings is equivalent to
one disjunctive test on that subject). The Boolean domain has the two
inhabitants, both of which the coverage pass explicitly checks, or a
whole-value binding. With exhaustive coverage, the shared-arm test is
true for every admitted input. The source annotation still imposes its
ordinary type constraint. This is not a new Lean theorem or a complete
Rust-to-Lean correspondence certificate. General products, effectful
pattern defaults, inferred disjunction domains and nominal or
branch-local annotations are separate obligations. A value binding
whose alias lies *outside* an inner type annotation is also outside this
fragment. For example, the ordinary `my ((x:int) as y)=user_id {value:3}`
binds `y` to the unconverted record when a user conversion to `int` is
present. The analogous choice must not bind `y` to the converted integer;
its old unsupported diagnostic is retained until both views can be
represented.

The regression fixtures compare the full inferred declaration types and
execution with single typed-binder reference programs. They include
adjacent, reversed and overlapping ranges, a singleton filling a gap,
arbitrary-precision bounds, Boolean alternatives, whole and branch
aliases, ML stages, partial application, lambdas, lexical type aliases,
local and global bindings and evaluation order. Negative controls keep
non-total, wrong-domain, mismatched-binding, shadowed-type and
branch-local cases outside the accepted fragment. The Playground probe
checks fresh compilation and execution, an editor analysis, and a
successful, failed and restored edit at the coverage boundary. The
linked local-module control verifies the ordinary compiler and
Playground; the explicit CPS compiler still rejects the enclosing
module declaration in both the choice and its plain reference.

Run from the repository root:

```sh
cargo test -p yu-core --features syntax --test scalar_choice_bindings
(cd web/playground && npm run build:wasm)
node notes/verification/scalar-choice-bindings/check-playground.mjs "$PWD"
```
