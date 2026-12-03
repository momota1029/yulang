# Late S4 design check: preserve linked receiver and item

The [strict Lean probe](S4Correlation600.lean.txt) uses the actual before-write
state from the original Keep source and the two fitting full nominal models.
A receiver equivalent to list(any) occurs; an item equivalent to μ occurs.
But no one fitting model has both components, even up to mutual subtyping.
The exact RootRow and nominal singleton invariance force those two items
to be equivalent, contrary to the actual record observation. Therefore
combining separately principal marginal results is insufficient.

For the general recursive source branch, the same all-depth calculation
needs only the actual record RHS equation and the one-way RHS→return
bound. At the item, use the genuine return→item alias from the exact
S2 prefix of the authored earlier recursion. Other declared recursive
rows may coexist. This gives the canonical lower comparison in **every
fitting model**, not model existence, not equality in every model, and
not the new fixed S4 proposition. The two concrete files already have
a computed, fitting least item via S4Transport600.

For the next S4 proposition, use the model-retraction/whole-model
shape of §10.21 (its output-only instance corollary is not enough for a
joint boundary). Preserve original return/RHS/item positions, their
alias and receiver argument in one valuation, and compare the positive
item before inspecting its actual K2 position. For multiple self-recursive
declarations the source binder rows are separate; any proof of constructing
the full witness must still close all original equations, including the
non-selected recursive rows and the outer receiver equation.

The last probe instantiates this claim on a separate canonical original
with two written recursive binders. The second binder's field is again;
the written bounds for both RHSs remain, but only the second return
has the item alias: [(41,40),(45,44),(44,51),(51,44)]. This is an
actual source case for the lower comparison, not yet a general solver
witness for every multi-binder file.
