# Publishing projections of an annotated initializer

A whole product annotation is a constraint on the value being matched
(§3b.7, §4.1–2). The public types and actual values must agree:

```yuami
pub (x,y):(float,int)=(1,2)
say (x,y)
```

This publishes `x: float` and `y: int` and prints `(1.0, 2)`. The
integer-to-float widening is not optional just because the two fields
are exported separately. An alias *inside* a whole annotated pattern
also observes the converted product; a separately retained source value
keeps its original representation and fields.

The ordinary checker already validates the annotation. The register
header reader also resolves its conversion shape. Global initializer
items retain that shape until evaluating the initializer, apply it once
to the result, and then call the existing `bind_result` to publish the
projected values. This is the same order used for local value bindings.
Embedded annotations remain on their original patterns, so this does not
introduce a second conversion. It does not extend the syntax or semantics
of outer aliases, pattern matching or annotation resolution.

The finite product conversion and projection kernels are already
separate from their source lowering:
`Yulang.CommonDeclaredCastEvaluation.evaluate_product` sequences the
child conversions and returns the product of their results;
`Yulang.CommonDeclaredCastCost.run_bound` bounds work on the finite plan.
This repair keeps the existing conversion shape on the route to
projection and does not change these Lean statements or establish a
general Rust-to-Lean correspondence.

The fixtures cover numeric widening, singleton and nested tuples,
record narrowing and spread, an optional field with a conditional
default, scalar type aliases within the product, whole checked aliases,
public type reports, preservation of a reused initializer, and RHS
effect order. Wrong types, tuple arity and required record fields are
rejected by the source checker. Plain grouped equivalents, ordinary
script execution, explicit register compilation, and the normal CLI are
compared. Plain `check` and both typed reporting modes validate the same
programs without building an executable image; invalid inputs are
rejected before any output in all modes. The Playground uses the ordinary script path; its fixture
checks that path's established behavior, including invalidating and
restoring the edited annotation. The repair is to register lowering,
not a newly supported Playground feature.

Run from the repository root:

```sh
cargo test -p yu-core --features syntax,cps-experiment --test projected_value_annotations
(cd web/playground && npm run build:wasm)
node notes/verification/projected-value-annotations/check-playground.mjs "$PWD"
```
