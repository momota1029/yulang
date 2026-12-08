# Lexical reuse receipt across several sites

The implementation allocates local IDs monotonically. Saved template owns
the half-open interval [first,last). The surrounding environment contributes
IDs < first, with family-centre and operation identifiers in separate
constructors. Each use starts at a new counter ≥ last, consumes exactly
last-first IDs, and changes only template locals. Prove exact evaluation
for two consecutive uses and reflect independent values and rows from one
combined valuation. This proves allocator/local readback transport; it
does not claim that a particular delayed let packet supplies its open
obligation equivalence everywhere, or that both's full emitter already
passes.
