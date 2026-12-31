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

The check reads the written pattern. It descends through nested products and
reports the first component that can miss a value, with or without a written
type: §3.4 admits only patterns that must succeed, so `pub f((0:int,x)) = x`
is rejected as well. A component written as `never` leaves no value to miss,
so such a product is accepted. Product alternatives keep their own coverage
check. Aliases and transparent grouping retain their ordinary meaning.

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
