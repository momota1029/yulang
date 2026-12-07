# C689: exact scope and the latent row in the send example

The new Lean outer entry returns a captured-family signature before the
caller supplies a valuation. Its original AST is a shallow handler that
invokes the continuation in the operation arm. In the pinned rule in
[§10.5.2](../../spec/10-inference-core.md#L182-L222), that continuation
has the *original* input row, not its residual. No second capture is
performed on the operation arm. Thus the least computation for this
specific Lean source has empty immediate row and one latent family atom.
The two acts can occupy distinct resolved table indices.

`ShallowBoundary.lambda_exact` applies also when the two interpreted
signatures differ: if the request has result A and key kr and the
handler has result B and key kh, the raw core's least computation uses
B as input, A as output, and retains kr in the latent row. This raw
typing is not the same as the checked *uniform family* interface, which
requires invariance at the two source references. A deferred mismatch
must not be relabelled as an untypable raw term.

The shortened arrow in §10.26.5 is not treated here as a proof that the
continuation's latent row is empty. Making the type explicitly pure
would fail in the unchanged shallow model, as the Lean negative control
shows. No surface-syntax or semantic rule was changed. If a future
task requires equating that example with a literally empty latent
row, this discrepancy must be resolved before such a theorem is fixed.
