# C681: finite-rank inner comparison packet, preserving binder equality

At a single fixed depth/rank, turn the arbitrary-source comparison to a known arrow into one fixed comparison against the same arrow with bottom input, and an existential domain-demand branch. One test at its declared domain is necessary and sufficient for the entire argument-probe context at that rank.

Conversely, an arrow with unknown input and output compared to an arbitrary finite target has three parts: fixed comparison using top input and bottom output; one lower bound per actual domain-demand branch (meet of the branch); one upper bound per actual result-demand branch (union of the branch). The arrowResult probe recurses in its payload at the same rank. Argument uses one less; keep those ranks in the proposition.

For the compact domain `(a → a) → bottom` this yields a finite disjunction of packets with tests on the same finite approximation of a. The source of a remains the real declared binder, and quantification over all ranks/depths and consistency across the disjunction are not decided by this step. No new specification, no parser change and no compilation to existing unchecked alternatives.
