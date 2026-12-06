# I-134 preparation: preserve shared row substitutions and exact operations

The new translation acts on the existing `Yulang.Effects.RowExpr`,
does not change variable names, and commutes with symbolic substitution.
For every shared-variable environment, evaluation before or after
transport produces exactly the same encoded occurrence list, including
order and local barriers. The previously proved `RowSubset` iff thus
reflects and preserves comparisons for every given environment and
simultaneous substitution. It neither solves an open environment nor
defaults an unconstrained variable to empty.

The existing `OperationKey` also preserves the operation spelling
separately from the family and the ordered parameters. Encoding and
decoding this representation are exact in the round-trip direction.
Projecting to the family, selecting an exact operation for capture,
and reporting the remaining family keys after a partial operation
handler commute with transport. Two distinct operations can have the
same family key; a shared family name therefore does not justify
capturing the other operation or erasing the whole family. The synthetic
examples use both a different operation and a protected occurrence.

This is preparation over the existing strict Lean kernel. It is not
a new runtime schema, completed source elaborator, coverage checker,
type inference implementation, or final I-134 proposition.
