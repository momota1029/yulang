# I-144 C695: exact discharge against a constructor-aligned target

The failure of a fixed finite source catalogue quantifies over **all**
computation targets. It does not rule out finite exact discharge on a stable
class of targets. Design a polarity-indexed observation tree whose leaves
have actual, independently supplied extremizing valuations. Its internal
nodes are covariant same-tag variants and pairs, and arrows with fixed
effect rows (contravariant argument, covariant result). The target has the
same frame, but arbitrary types at its leaves.

The decision obligation factors exactly along the frame: for any assignment
type and either initial polarity, inclusion for every valuation is
equivalent to inclusion of the mixed structural envelope, and to inclusion
at the finite list of actual leaf extremizers. This rule relies only on
existing subtyping semantics. The envelope itself need not occur at an
actual valuation. The tree and any matching test are auxiliary; neither
shrink F nor recognize any special source AST.

For the authored nested invariant input, instantiate the rule at Top and
Bottom, with the wrapper tag and both arrows unchanged. Admit arbitrary
intersections of such comparison targets, not arbitrary outer unions. Check
the boundary by reusing the already-proved finite-list separation on the
union of the two endpoints. The universal shadow should still remain
pending on unsupported targets. Do not mistake this scoped result for one
principal scheme over all targets.
