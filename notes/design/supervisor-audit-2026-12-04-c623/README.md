# Supervisor audit of I-119, C623–C624

2026-12-04. Reviewed C623 `b8e9b5c2ba480768d69c7e52a0324046e1d0dccf`, the C624 replay at `9d5d7078afdb`, both handoffs, and the terminal-child question. Read the language spec at `integration/m1-final` commit `5ae7afea87ba`.

**The frozen I-119 proposition is false.** `GeneralDeclarativeI65I74SurfaceA2I119Goal622.lean` has blob `6edab866280f0f5c980665b1ca77d690cfcb0e02` at the C622 freeze, C623, and C624. Lean checked `C623Body.frozen_positive_has_counterexample` against that exact proposition. Its proof applies the forward implication to the canonical bytes at occurrence 15 and supplies both authored witnesses. Every wire is then rejected because those bytes decode and `realize` returns `none`.

The on-disk fixtures agree byte for byte with the Lean inputs (883 and 887 UTF-8 bytes). The sole difference is the selected `LeftLabel seed` body, from `"左"` to `rose::one`. The original passes. The altered file fails even with its recomputed exact wire (write addresses 87, 107, 86 and binder use at bytes [868,876)).

## Missing forward premises

`AuthoredCompletedRelease622` checks both selected children's signatures, method names, shape, associated output equalities and enum occurrences. `Replay622.child` also matches the actual implementation body against `.string _` at both calls in `realize`. The audit found two omitted fields at this boundary.

1. `x.leftImpl.body` must be a string literal. The C623 fixture witnesses this omission.
2. `x.rightImpl.body` must be a string literal. An independent Lean probe keeps the left child valid and uses `azure::one` on the right. It proves canonical ingress, both authored premises, and rejection for every wire.

The parent constructor check is present in `AuthoredCompletedRelease622`. The downstream literal check is present in `OriginalAfterRead622`. Comparing the remaining guards found no further omitted fields of this kind. In particular, `Reads` forces equal results for a shared output variable, so replay's first-match lookup adds no requirement. Unselected bodies can move byte offsets and are outside the body guards.

## Language spec and byte ingress

The fixture's `rose::one` has enum type `rose` under §4.5. The method implements a signature returning the built-in `str`. Its `type out = rose` supplies the associated type separately. The fixture has no applicable conversion to `str` under §6.5. The body is ill-typed under the current spec, which makes its admission a modelling omission. The replay's literal restriction is specific to this fragment. See [§4.1 and §4.5](../../../spec/04-types.md) and [§6.1–§6.3 and §6.5](../../../spec/06-roles.md).

**The byte-ingress theorem holds.** `canonical_original_byte_ingress_holds623` proves `∀ bytes f q, CanonicalSource bytes f q → decode bytes = some f` for the actual decoder. The proof takes arbitrary canonical bytes, reconstructs the declaration and final-call blocks, and composes UTF-8, framing, parsing, and respelling. Its only hypothesis is `CanonicalSource`.

## Verification

Rebuilt 28 focused modules and checked three audit inputs from a detached snapshot with Lean 4.35.0, `-j 1 --trust=0 -DwarningAsError=true`, and a fresh output directory. Reused 4,538 C620 prerequisite objects after checking that their sources and imports were unchanged. The refutation, ingress, and supplemental proof dependencies are limited to `propext`, `Classical.choice`, and `Quot.sound`. The focused sources contain no `sorry` or `native_decide`. Ran the C624 actual-file replay and the independent Lean probe. The full package build, Rust type checking, and the complete reverse implication were outside this audit.

Probes and logs are in `/home/momota1029/yulang-c623-audit-2026-12-04/`.
