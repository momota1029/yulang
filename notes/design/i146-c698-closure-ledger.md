# A closure-typing obligation must not be discarded by a let

The first generic lexical partial evaluator has a boundary bug, even
inside CandidateF: a value-let whose RHS is a lambda containing a literal
used as a callee, followed by an independent call of the outer parameter.
Because the invalid lambda was not executed, the first internal builder
returned checked syntax although the independent source judgment has no
result. This was not an exterior outcome. Keep this counterexample.

The revised pass records a fresh obligation whenever it creates a
closure; it discharges that obligation only after its body is successfully
executed or reified. Absence of uses is not evidence of well-typed RHS.
Any outstanding closure leaves the original packet to be deferred.
This repairs the demonstrated failure without a fixture-shaped
recognizer. It is not a proof of arbitrary higher-order typing: relating
all environments, fresh instances and reified domain requirements is
still a separate obligation. Preserve the old builder and proof.
