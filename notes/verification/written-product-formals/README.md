# Totality in written positional function arguments

A function parameter must match every value admitted by its written type,
including when the declaration is unused (§2.1, §3b.5, §4.2).

```yuami
pub f((0,x):(int,int)) = x
say 2
```

The argument `(1,2)` belongs to the declared domain but cannot match the
pattern. Previously the unused declaration could pass and print `2`, although
an invocation encountered an unsupported integer pattern. The preflight now
reports `RefutableParameter` at the literal, independently of invocation.

For a closed positional product, each component supplies a value witness only
when its written scalar or Unit type resolves using ordinary lexical
resolution. This applies both to a written product type and to complete
component annotations. The check descends through matching nested products
and reports the first refutable scalar leaf only after all siblings have
supplied evidence of inhabitance. It deliberately defers an inferred or
unresolved component, `never`, nominal and record domains, overlapping
annotations, and product alternatives to their existing pattern typing.
Thus a product with an uninhabited sibling does not become spuriously
refutable. Aliases and transparent grouping retain their ordinary meaning.

The resolved product rule in
`Yulang.ScopedCasePatterns.TotalTyping.pair` composes total component patterns;
`TotalTyping.matches` proves that such a resolved, typed pattern matches
every value of its input type. These definitions describe the applicable
§6 kernel obligation. This patch does not prove that Rust source resolution
corresponds to the kernel or extend general choice-parameter coverage.

Run from the repository root:

```sh
cargo test -p yu-core --features syntax,cps-experiment --test written_product_formals
(cd web/playground && npm run build:wasm)
node notes/verification/written-product-formals/check-playground.mjs "$PWD"
```
