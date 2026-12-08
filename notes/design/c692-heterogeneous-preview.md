# C692 after the milestone: heterogeneous saved-closure preview

This is a **separate checked prospective entry**, not a change to C692's
fixed entry or its recorded counterexamples. The source fragment F and
independent declarative relation are unchanged. The compiler traverses
name-resolved AST structurally (no solver fuel or per-input recovery).

Lexical slots contain either a monomorphic computation or one saved
closure descriptor. A descriptor's recovered captured environment can
vary with the semantic valuation and live environment, but its local
parameter type is uniform and determined by the compiled syntax. The
compiler picks a variable by the resolved slot, never by inferred type
or closure body text. Each call keeps the chosen argument and the
body's own local witness; the descriptor shares its capture. Formation
tests existence at pure bottom, while calls use their actual argument.

The generated cases are variables, literals, lambdas, lambda lets, pairs,
and applications, with a closed certified fallback. Term packets are
exact for every valuation, live environment, and semantic result.
`SavedPreview.actualHetero_principal`: the earlier `g = \x -> (f x,x)`
source, with Int and Bool uses and an effectful sibling, now has one actual
indexed scheme from this prospective entry, exact at all valuations.
`actualHetero_inhabited_at_every_center` independently witnesses existence
for every semantic center. `reject_sound` preserves safety without F.
The previous AliasEntry still returns the same saved residual.

`Remaining.admitted_gap` changes this to the open body
`\x -> variant 17 (f x)`. It belongs to F and is independently typable
in every valuation, but this prospective compiler does not compile the
open variant. The actual entry inherits its original exact residual and
does not reject. An explicit constructor rule and analogous general rules
are still needed; no whole-F result, new surface syntax, complete
witness validator, or Rust behavior is claimed.
