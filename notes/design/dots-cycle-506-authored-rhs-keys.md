# Fixed whole-row ordinary wires: no supplied fallback

For an ordinary direct wire with the original particular row, each observed
projection may be read from the literal variable names in the right-hand side
of the stored original equation, in the order of the translated expression's
lookup list. Logical substitution leaves structure and traversal order unchanged.
In every capture accepted by the original checker, those zipped keys equal the
keys actually used. If several such rows consult the same projection, any accepted
capture must give them the same key. A first matching claim therefore suffices
to reconstruct the observable signature; unconstrained keys need not be sought.
Malformed row syntax or mutually inconsistent claims are not accepted merely
because they yielded keys: the existing exact mixed replay must still pass.

The target is complete for a fixed ordered mixture in which every ordinary wire
is a direct particular row. No choice of native origin, ordinary witness wire,
or language-visible outcome is introduced. Recursive structural ordinary wires
and frozen endpoint pairs are explicitly outside this no-fallback fragment.
