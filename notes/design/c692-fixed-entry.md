# I-144 C692: the frozen generalized-application entry

`Outer.run` is the C692 freeze. `Outer.FixedExactC692` quantifies over
every admitted Program and source input in unchanged C690 F, then
independent semantic valuation and result. `Outer.FixedPrincipalC692`
asks for one actual returned scheme on each inhabited such input.
`Outer.FixedRejectionC692` has no F premise and checks all valuations.
These definitions precede the proofs; no solver test defines membership.

The only new output is an indexed symbolic plan. It is generated from
the actual pending source AST by let, lambda, application and the
ordinary constructor rules shown in the source files. In the supported
generalized RHS case a plan retains the actual scoped lambda body's
model with a single capture vector. At a call of the generalized
variable, the inferred least *argument* specializes the latent result.
It does not choose one globally least *closure*, which need not exist.
Existence of a pure RHS typing is a separate obligation and is
equivalent to checking the pure-bottom argument, not to checking every
call at bottom. Unknown obligations are not source rejection.

The previous cycle's typable deferred source using the same identity
at Int and at Bool now has one actual exact/principal symbolic plan. The
same captured computation and row participate in both calls; check a
second example with a nonempty capture. Int at the Bool operation
valuation is empty, while the Int valuation is inhabited. Whole-F
(a),(b) are **false for this fixed entry**: a generalized lambda that
escapes as a value in an otherwise typable family program still leaves
the original residual, with no returned scheme. (c) is proved for this
entry. Nothing alters C690/C691, F, or public syntax. Existing family
source carrier is Resolved 1; no full scope/whole-Lake/Rust claim.
