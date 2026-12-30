# Whole-domain coverage of annotated scalar formals

An unused function with a written scalar input type still has to admit
every value of that type. For example, the declaration below is not
valid, even though its body is never invoked:

```yuami
pub f((..0 | 2..):int) = 7
say 3
```

The integer 1 falls between the two inclusive ranges. A previous
compiler accepted this declaration and printed `3`. A whole annotated
formal disjunction with a gap now reports `RefutableParameter`.
Literal tests outside its resolved input domain report
`InconsistentTypes`, rather than silently passing the unused-declaration
check. Such a diagnostic precedes any output, including in CPS.
The same checks apply to lambda parameters and linked module functions.

The check is limited to a written inhabited scalar or Unit domain
identified with the usual lexical type resolution, and ordinary
integer/Boolean alternatives. A branch-local annotation is not the
whole input type. An unresolved alias or an apparent scalar name that
resolves to a user-defined nominal type is not treated as a builtin.
An opened constructor named `true` or `false` is not assumed to be a
builtin bit. A tuple with an uninhabited sibling, and `never` itself,
do not have this whole inhabited-domain witness.

The same scalar coverage sweep used for ordinary cases checks the
alternative set, independently of its spelling or ordering. This is the
integer coverage criterion formalized by
`Fresh.IntegerCoverage.exact_coverage`; the Boolean case requires both
bits or an irrefutable binding. The shared scalar alternative reader also
preserves the binding-name equality of §3b.6. This is a local
source-domain validation improvement, not a new theorem connecting the
Rust frontend to Lean. Total scalar choices in a written integer or
Boolean domain also have a [whole-input binding path](../scalar-choice-bindings/README.md).
General choice parameter lowering remains a separate obligation.

The negative fixture checks dormant finite literals, a range gap in
both orders, repeated bits, nested lambdas, grouping, aliases, local
modules, and domain mismatches. Controls cover adjacent and overlapping
ranges, a singleton filling a gap, both bits, and a wildcard. They
also check that uninhabited domains, branch-local annotations and
shadowed canonical names are not spuriously rejected. These controls
establish no new runtime support for the unused formals. The Playground
check compares a failed edit to a fresh compile and restores the
accepted source.

Run from the repository root:

```sh
cargo test -p yu-core --features syntax --test formal_scalar_choices
(cd web/playground && npm run build:wasm)
node notes/verification/formal-scalar-choices/check-playground.mjs "$PWD"
```
