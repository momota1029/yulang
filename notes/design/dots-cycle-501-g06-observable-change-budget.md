# C501: observable changes have a budget, not a step deadline

In the fixed ordinary problem, the projected equation list is a filter of the
same finite original list. An inclusion of backed rows implies a sublist
relation, not just inclusion of distinct elements. At equal lengths the lists
are literally equal. If the exact checker changes with both readers unchanged,
the projected list must therefore strictly lengthen.

For each prefix of a completion sequence, count observed changed transitions
(at most one count per index, with any packet as witness). The count plus the
initial supported length is bounded by the current supported length, which is
at most the original ordinary list length. This is a bound on the number of
observable changes under the specified fixed inputs, not on their time indices
or on scheduler steps.
