# C684: do not force the same observation witness across fields

The single-tag obstruction from C683 is preserved. Instead, require the
following weaker certificate of a value family with syntactic bounds:
at each depth and rank and for each comparison type, a comparison
holding for every local valuation implies the comparison with the
corresponding bound. A strong tag envelope supplies this certificate
when applicable. A coherently oriented field supplies it by substituting
its achieved endpoint, not by asserting a false tag test.

A record's channel constraints are conjunctions with valuation-independent
label tests. Move the universal quantifier through those conjunctions,
so different fields can justify their exact bounds with different witness
valuations. For an arrow under a universal comparison, source direction
also decomposes into stable demands. Target direction has an existential
choice of an argument branch: use only an already certified strong-domain
envelope to extract that witness. Do not move a universal across an
arbitrary existential or infer global least/greatest assignments.

Try the actual mixed-frame record control from C683. Its first field
combines a local payload with an arrow of different shape. That field is
oriented separately; the other field can use a different orientation.
The authored AST, repeated local variables, and earlier entries remain
unchanged.
