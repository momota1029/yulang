# G06 C499: ordinary constructor wiring at recursive source expressions

Use existing translated `Expr`, not an alternate source grammar. A finite
wire stores only indexed ordinary constructor rows, child logical names and
ordered child wires, or directed ordinary bound paths for a lexical leaf.
Constructor labels/keys and expected child expression order are reconstructed
from the source; never create a row or recursively read from the wrong mode.
In particular an invariant nominal takes actual-mode parameters even when
its enclosing expression is read in a lower or upper mode.

First prove that every accepted wire gives the existing inductive `Read`,
uniformly for every ordinary state, lexical map, mode and translated expression.
Then separate lexical `Tracks`, lower/actual/upper wires, exact clause placement
and the independent head evidence before connecting to the fixed G06 argument.
The condition does not prove authored alias equations are ordinary bounds,
no source authority is inferred, and availability is not actual child issuance.
