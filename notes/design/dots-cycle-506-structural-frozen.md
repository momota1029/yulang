# Fixed structural and frozen ordinary certificates

For structural ordinary wires the supplied old capture-path validation
compares the two original checked path endpoints to the same literal lexical
key. Collect that literal key from the successful forward path. Primitive,
nominal, record, variant and join children are walked in original order;
when the old structural wire passes, its projected lookup list is precisely the
same traversal as logical substitution, with nominal children in actual mode.
The old full recheck still validates constructor rows and reverse paths.

For endpoint-centered ordinary wires, every old frozen binder is observed
as lower and upper by the two actual equation wires. Its center either
already has an actual-key claim elsewhere or is not forced by any equation.
In the latter case set the center to its own lower key: the old frozen proof
supplies both directed bounds between lower and upper by transitivity, so
reflexivity at lower and the transported directed bounds preserve all four
tests. Native leaves ignore centers. If both arguments hold, no caller
fallback and no search over ordinary captures are needed at fixed input wires.
