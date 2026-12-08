# Mixed lexically linked continuation and independently used payload

Reuse C693's relay recognizer unchanged, but allow directional refinement at
the other observable lexical slots instead of requiring equality. Give the
payload its own directional extremal bound; do not impose the contradictory
polarity of a continuation's ordinary arrow domain on that same type variable.
The continuation is not an ordinary observable: every occurrence must be a
saturated linked relay, which has the same computation at every assignment
when authored input is uniformly included in output (checked by Uniform).
Transport must preserve each actual independent Typing result, not merely
choose a new common upper bound or classify inference status. Arbitrarily
nested binders, captured polymorphic lets and nested handler arms respect
the same context rule. An ordinary unpaired continuation is excluded.
Keep F, C693 residuals and C694's exact-old-View contract unchanged.
