# C686: exact symbolic effect conditions for a finite comparison

Continue C685 without editing the frozen input, inference contracts, or old
modules. For a finite compared domain D and the weak semantic arrow S(R),
separate direct shape/role, input-effect, output-effect, argument, and result
probes. Fix one arbitrary occurrence p at a time. An accepted nonempty input
row yields an accepted singleton input. An accepted output missing a required
p yields an accepted co-singleton output. Hence the effect obligations reduce
to Boolean formulas in actual row membership at p, not an enumeration of row
predicates. Retain the bottom argument test and top result test separately;
neither can be omitted. Check the all-output case and the case of a supplied
captured output row. This is a per-finite-domain exact comparison, not yet
an open solver scheme or automatic decision for arbitrary row predicates.
