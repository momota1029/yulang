# Compound generated guards (extension to C702)

The old single-site rule leaves a typed source residual when a computed
conditional returns the union of two distinct symbolic call results and
that result is itself a condition. This is not a language-design
choice: the existing declarative rule requires a subtype of Bool,
and a union is below Bool exactly when both operands are below Bool.

Define a partial value-type algebra: Bool and Bottom produce no
checks, an outward result name produces its own singleton, and union
combines the two finite check lists. Other symbolic value
constructors remain undecided. No input contains a guessed producer,
assignment, or expected code. Prove, for every supported value term
and arbitrary valuation, equivalence of the declarative Bool upper
bound and obligations at exactly the recorded result names. Prove
each recorded name has its real outward owner; narrowing only values
produces an admissible valuation and preserves all effect rows.

Factor the guard action as a parameter of the same joint ordinary
traversal, preserving the original local transition as a specialization.
Use the new compound action at the actual nested-branch counterexample.
No final fragment or exterior is fixed; existing declarations and old
counterexample proofs remain unchanged.
