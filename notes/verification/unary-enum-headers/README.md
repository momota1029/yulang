# Ordinary unary enum header parameters
A resolved nominal enum with one direct value parameter can appear in an
ordinary named function's checked input and result signature. Its payload
port is connected to the named header variable, not a fresh independent
value. Complete signatures keep the rigid variable, and partial headers
use the connected inferred center. A covariant payload can have a common
union upper bound; a concrete incompatible result still fails.

The runtime only opens a named argument (optionally parenthesized) of an ordinary non-product
user enum at an inferred named function's direct identifier formal or
result. Computation formals, continuations, lambdas and the designated
standard error/option families retain their own checking and permission
rules. The runtime uses the declaration's owner, not the spelling of the
enum, and preserves the original payload and tag.

```sh
cargo test --locked -p yu-core --features syntax,cps-experiment --test script_unary_enum_headers
node notes/verification/lexical-reference-annotation/check-centers.mjs cli target/release/yulang unary-enum-headers
node notes/verification/lexical-reference-annotation/check-centers.mjs playground . unary-enum-headers
```

These regressions concern the resolved nominal constructor, rank-one
value binders, and the polarity rule of §6.5. They are not a proof of
Rust's correspondence to the full Lean inference kernel (§6).
