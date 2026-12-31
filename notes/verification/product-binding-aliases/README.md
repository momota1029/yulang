# Product binding aliases

In an irrefutable product binding, `as` retains the entire subject
([§3b.5–7](../../../spec/03b-patterns.md)). The binding checks the
initializer just once, then binds the projected fields and the alias.
The direct register lowering preserves the complete pattern, so it
cannot reuse a tuple's storage for its fields while the alias retains
the tuple.

A written annotation on the whole pattern constrains every binder:

```yuami
pub (x,y) as pair:(float,int)=(1,2)
say (x,y,pair)
```

The types are `x: float`, `y: int`, `pair: (float, int)`, and
the output is `(1.0, 2, (1.0, 2))`. A nested annotation instead
converts only its own input:

```yuami
pub ((x,y):(float,int)) as pair=(1,2)
say (x,y,pair)
```

The output is `(1.0, 2, (1, 2))`: the alias is bound outside the nested
conversion and retains the original `(int, int)` value. Grouping the
same binding does not change these rules. The irrefutable pattern
checker still rejects duplicate binders, refutable patterns and
incompatible annotations. The global header counts the names bound by
products and their aliases along with single-name declarations, so a
later shadowing declaration cannot be treated as a unique earlier
binding. In particular, a subsequent `my x=9` changes `x` without
changing the earlier tuple in `pair`. A scalar definition such as
`my x as old=9` also enters each of its names into this table
independently. A literal or function can be referred to before its
declaration even if a later product shadows its name (§2.1).
Initial lookup uses the first declaration of each name: a projected
binding remains initialized at its pattern, and a later scalar must
not preempt it. If the only ordinary declaration for a name is first,
it retains the ordinary forward-reference path even when products
subsequently bind that name. Multiple ordinary declarations keep the
existing source-ordered path; this is not a general expansion of the
register subset for repeated ordinary names. The source checker still
rejects reads of effectful or projected bindings before initialization.
All aliases of a scalar declaration share one initializer and value.

The resolved pattern model in
[`ScopedCasePatterns.run_alias`](../../../lean/Yulang/ScopedCasePatterns.lean)
states for every pattern, environment and subject that the alias adds
the original subject to the successful binding view, preserving the
child's trace and failure. It is applied here at the checked annotation
boundary rather than changing inference or the pattern kernel. The
Rust lowering, including construction of the declared conversion, is
not thereby proved to correspond to that Lean model.

The native regressions compare the ordinary script, public types and
register execution, including mixed annotation/alias positions,
record and tuple cases, shadowing, ordered effects and invalid input.
The Playground fixture compares the same ordinary path with grouped
equivalents and edits the annotation in place. Run from the repository
root:

```sh
cargo test -p yu-core --features syntax,cps-experiment --test product_binding_aliases
(cd web/playground && npm run build:wasm)
node notes/verification/product-binding-aliases/check-playground.mjs "$PWD"
```
