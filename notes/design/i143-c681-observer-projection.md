# C681: remove the observer context from the real bound check

For arbitrary concrete Common upper U, compare an arrow with input A, fixed output R, and fixed rows to U. The fixed guard is the existing comparison of the same arrow with top as input to U. It is necessary by contravariance and already controls every observation except positive-rank arrow argument probes; zero-depth/zero-rank behavior is retained explicitly.

At each depth and rank, an arbitrary argument probe asks whether its input context type q is below one whole rectangle branch of extracted domain demands. Replace the universal over q for that branch with the single choice q = meet(branch). This uses exact finite contextual comparison and not a finite list of instantiations of the remaining repeated binder.

In the real C680 AST, separate the fixed guard and the quantified comparison of each actual branch meet to the finite approximation of `(a → a) → bottom`. Prove equivalence with the independent declarative condition for all AST keys/results in that family. Do not claim elimination across all depths/ranks, a solver for the rest, a returned alternative for the refuting input, or a frozen change.
