# Constructor bridge by conditional minima

For one ordinary Step and one interpretation γ of its scoped names,
`ExactAt` means the source types at a result iff every emitted ledger
entry holds at γ and the emitted minimum lies below the result. The
assumption is used on child steps only in the induction, not supplied
by the caller at the root. Constructor proof uses independent source
rules and Common subtype, plus the old Packet.exact to compare an
actual internal packet. An unsupported constructor keeps its previous
residual. This addresses one general constructor layer, not a full
I-145 frozen exterior theorem.

Later, the explicit quantifier over fresh slots in a lambda or saved
polymorphic value will require a model-indexed version of ExactAt.
Do not collapse every child to a monomorphic minimum in that case.
