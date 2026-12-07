# Yulang cycle 688: I-143

## Result

The real resolved-AST regression `FactoredAudit.sameTagUnion` now resumes through the checked adapter instead of remaining deferred. Its executable outcome has one alternative and no residual. The actual record keeps the original author syntax: the selected local A is also the local in `A → A`; the independent B occurs in both the tagged union and the second component of the pair. The replacement comparison samples fresh A and B = bottom **at both B occurrences**. A Lean theorem rules out every legacy all-fresh lower certificate for the factored payload, so adding another syntactic rule alone could not have corrected that comparison. The new code constructs a two-sided certificate and threads it through the original arrow, selected local, and mixed record layouts. Wrong label, shared-slot, and bad-function controls are checked separately.

Theorems `CheckedMasked.exact`, `CheckedMasked.retains_pending`, and `CheckedMasked.principal_criterion` distinguish exactness on checked admissible inputs, model equivalence for deferred residuals, and contextual principality. `MaskedSingleton.singleton_principal` proves principality from those first premises and an actual singleton alternative list. The named AST results are tests run by Lean's executable guards. The theorem specializing principality to the named record spells out the coverage and singleton premises; it is not a claim that the closed guard was separately reduced to a kernel equality. The original C142/C143 universal statements were not changed.

## Symbolic family and grounded inference

`SymbolicSend.compile` is a separate source-derived checker. Its recipe and independent typing agree for every meaningful valuation, sharing the same source-bound center across the input type, output type, and invariant latent effect. Captured and newly introduced indices are kept distinct. A same-body negative control shows that an actually operation-local universal binder requires the argument type to be a subtype of bottom; the old alternative cannot stand in for a justified fixed-Int one. Per-valuation ground keys collapse invariant aliases only when their actual arguments agree, and commute with the signed residual filter. There is no uniform numeric key for an unresolved family parameter.

`SymbolicGroundLink.project` uses the original references to enter the existing actual solver after a ground valuation is supplied. Extra declarations or a changed resolved table index do not change the actual outcome. `GroundProfile.all_checked_projections_principal` proves coverage by one principal ground alternative for every base valuation of a checked named menu, under the stated source, membership, and projection premises. The finite profile for declaration IDs 71 and 72 is kernel checked over all four base types; executable row-alias and ambient-table controls test the same interface. No actual pre-valuation symbolic solver alternative is returned by this work.

## Verification and scope

Lean 4.35.0, revision eb6cafb7290e8bd5f2937522d8d804f58f02bafc, passed the focused run with `-j 1 --trust=0 -DwarningAsError=true`. All 42 new modules and 23 staged audits passed a separate sequential replay from their exact Git blobs, rebuilding the new objects over the previous pinned objects. Their outputs match byte for byte. 235 distinct staged axiom query names used only the standard axioms; 55 executable guard commands passed. The focused aggregate also passed and reproduced its output.

The live `integration/m1-final` pin is `55e4be90f503d85dcbeb4ba6507d0b8c9c73b2f1`; the prior work/report baseline is `021801b14c3382fb2e396181a13f4c65eb755655`; the verified seal commit is `d354fb8b34e82335b6aba772f08e46f54ad24479`. Work was appended to `work/dots-main` only, without force, merging, deployment, or altering the frozen sources. No whole-project Lake verification, full `tools/verify-lean.sh` run, Rust build, or hosted CI is claimed.

- [Strict verification summary](../design/i143-c688-focused-verification.txt) and [focused axiom output](../design/i143-c688-Focused-strict.txt)
- [Exact Git blob provenance](../design/i143-c688-git-blob-manifest.txt)
- [First remaining obligation](../design/i143-c688-next-obligation.md): have the actual outer inference return a symbolic family scheme **before** being given a valuation, then prove checked-scope completeness and principality from independent typing. General coverage and principality for arbitrary environments and resolved ASTs remain open.

Started: 2026-12-07T21:32:48.520Z. Terminal evidence recorded: 2026-12-07T22:22:51.700Z.
