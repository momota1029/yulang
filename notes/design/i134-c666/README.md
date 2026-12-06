# I-134 preparation: exact receipt through the existing RowFlow solver

This compiles the unchanged five-module `RowFlowSchemes` and `Effects`
closure and the three earlier exact receipt modules. Finite occurrence
lists form the existing solver's join algebra up to mutual inclusion.
An occurrence carries its exact family, ordered arguments and barrier
list; mere family spelling is not taken as a key.

For any row term (variable, empty, join) and every source valuation,
evaluating after encoding yields exactly the encoded original row.
Every original constraint/model is reflected and preserved on the
image of that encoding. If the existing solver returns a scheme, its
exact parametrization applies to these representations without choosing
some default row for the free variables. The scope is modeled supplied
valuations; arbitrary external numeric rows are not assumed authentic.

The executable controls actually call the existing solver: a forward
edge, a forced empty row, an unrelated nonempty slot and an unsupported
right-hand join. Barriers and declaring paths stay distinct. Mutual
extensional membership does not imply equal list presentation. No
runtime schema, parser, name resolution, source-to-constraint lowering or
new I-134 final proposition is selected. Unsupported input remains a
separate solver result, not evidence of a type error.
