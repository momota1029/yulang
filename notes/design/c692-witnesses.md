# I-144 C692: separate validation and first-class generalized values

The frozen `Outer.run` in C692 resolves the earlier unapplied-in-the-outer
compiler gap for calls to one generalized lambda. It and its remaining
counterexample are retained. The new finite gate consumes that actual plan,
computes signed-row purity from certified constructor evidence and compares
actual Common base/union types by their finite support. It distinguishes
a nonempty known instance, an empty valuation, an unsuitable supplied
argument, and unavailable checks. The unused-RHS control checks the
formation obligation even if the body doesn't use its binder. The positive
argument substitution theorem justifies checking formation at bottom;
it does not substitute bottom for the witnesses of actual calls.

The separate `Escape.candidate` handles first-class closure values. A
generalized variable used as a value has a computation parameter for its
own instance. Pair, record, field, branch, ordinary application, and
lambda retain constructor-composed witness data. The proof validates
checks against independent typing and uses subtyping only at the actual
computation/argument comparisons. Two exposed closures may take different
local argument computations with the same stored capture, including its
effect row. The witness gate confirms a positive chosen instance when
these checks are in its finite vocabulary. A failed explicit witness
does not empty the whole valuation; an unsupported ordinary arrow
comparison still returns pending.

The next known gap of `Escape.candidate` is a lambda that captures another
generalized lambda in its own stored environment. The supplied two-let
program is independently typable, inside F, and still pending under that
candidate. The new `FamilyReplay` fallback produces a finite generated
formula for this original source, with one actual captured type slot per
family center and a separate output slot, and proves its exact model
set for every semantic valuation. Specialization substitutes the chosen
closed type syntax into the same saved residual. Its existing certified
clause runner can return actual alternatives only if that check succeeds.
Exact residual compilation is not a success claim for the nested solver.

No authored type/operation syntax, Rust, or original fixed propositions
were altered. No result for all semantic rows and arrows is claimed.
