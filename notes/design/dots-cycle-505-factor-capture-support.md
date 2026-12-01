# C505: universal binding feasibility factors by binder and end

The four old literal atoms for each value or row leaf involve only that
leaf's own binder lookup and are exactly two comparisons at its lower and
two at its upper end. Capture centers do not occur in those tests. The
possibility of fitting a list therefore factors into the distinct binders,
and then two separate end searches for each binder. Every occurrence of a
single binder still shares the same selected lower and upper keys. Value
and row atom kinds remain distinct.

The endpoint choices are the original right variable names (and 0), not
new atoms and not arbitrary choices of model. With explicit collected
leaves, no product of all binder choices is enumerated; the two end
lists are scanned independently instead of enumerating pairs. This is
not a polynomial bound in the written pattern size, since invariant
descent can duplicate structural occurrences, or a runtime benchmark.
The old interface and leaf order remain unchanged.
