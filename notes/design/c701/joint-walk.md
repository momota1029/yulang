# C701 joint lexical walk experiment

The checked AST `\f -> f (\g -> f g)` is not part of the previously
certified syntax layers. Its ordinary derivation exposes two demands
on f. The nested function's type depends on f's evaluation row,
not its value. The inner g must survive wherever the first demand
uses it. A call policy alone cannot change which ledger entries the
closer can retain; a closer alone cannot certify an argument which
contains f's row. Parameterize the *same* ordinary lexical traversal
by both policies. Keep its monomorphism guard. Do not add a source-case
recognizer. Compare the actual compiled ledger and supported public
scheme with the independent, all-results, two-demand theorem.
