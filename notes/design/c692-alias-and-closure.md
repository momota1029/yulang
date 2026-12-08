# C692 local closure: source pruning, chosen replay, and forwarding aliases

## Independent judgments and contracts

The carrier is the old name-resolved family AST (`Resolved 1`) and its
declaration table. The existing independent `Typing` relation (application,
value let, lambda, variable with captured poly binding) is unchanged. No
discovered clause, found winner, or model is authorized as inferred input.
The fixed `Outer.run` and its failed whole-fragment propositions are not
changed by any of the separate followups below.

1. `Prune.code_exact`, for every scope, resolved source, related declarative
   and symbolic environments, assignment and result, preserves exact typing.
   Only pure lambda lets at the recursively recognized positions lose the
   redundant computed branch; other constructors use the original generator.
   `ClauseCount.branches_exact` predicts normalization size without allocating
   branch products. A length-`k` chain of unused identity lambda binds builds
   exactly `2^k` clauses before pruning and one afterward. This is a count, not
   a lower bound on decision procedures. A selected clause budget only
   returns the original model-preserving residual, never a rejection.
2. `NestedClosed.actual_principal` checks the old nested source at the
   selected Bool valuation, with the actual optimized/replayed entry. The
   normalized clause has exactly one certified non-splitting branch.
   `TinyClosed` exercises an actual request whose payload is then mutated.
   Literal clause receipts certify what the normalizer already returned
   and are not inputs to either source inference or the solver.
3. `PolyEta`: for every scope, declaration list, captured and ambient
   context, lookup to a stored lambda, and computation result, a forwarding
   lambda `\x -> f x` has the same typings as that original stored lambda.
   Inversion uses the independent application/variable/lambda rules and
   narrows the argument in the saved capture; the stored rows are preserved.
   `AliasWitness.compile` applies this structurally to arbitrary-length
   forwarding prefixes and recognized body constructors. Syntactic lookup
   must resolve to the generalized slot; no ordinary variable is substituted
   merely because the names/shapes look similar. Alias steps add no witness
   parameter. Independent use sites carry independent arguments but the
   captured environment stays shared. `AliasEntry.candidate` consumes a real
   previous family residual. The formerly open two-let example yields an
   actual single indexed scheme, exact at *every* semantic valuation.
   Our other positive AST has two forwarding aliases, two independently
   exposed closure values, and an ordinary request with an effect row.
4. The finite gate only checks a selected witness using supported type/row
   evidence. It distinguishes successful evidence, an unsuitable selected
   witness, and pending. The ground Bool certificate, symbolic principal
   scheme, and a checked instance are different outputs.
5. Next independent boundary: a heterogeneous captured lambda
   `g = \x -> (f x, x)` is not a forwarding alias. A source with `f = \x -> x`,
   using `g` at Int/Bool and preserving the same external request, is
   independently typable. Proposed controls `shape_admitted`,
   `declaratively_inhabited`, and `actual_pending` must operate on this
   unchanged-source AST, without supplying pre-generated clauses. If the
   latest symbolic entry returns its residual unchanged, that is a real gap
   of the implementation, not a solver refutation or a proposal to exclude
   the program from `F`.

## Heterogeneous-capture component, not an entry claim

`NestedWitnessLexical` takes an already compiled packet for the nested
RHS body and proves exact lexical application for arbitrary saved and
caller environments when the caller's argument has a least computation.
It reuses independent Typing inversion, changes the mono argument in the
saved environment, and existentially retains the nested body's own
witnesses, rather than falsely asserting a least output. A companion
formation theorem describes the existence condition at pure bottom with
witnesses retained. This does not assert that the actual top-level entry
now returns a scheme for heterogeneous closures.
