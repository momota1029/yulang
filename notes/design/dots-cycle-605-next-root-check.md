# C606 proposed scope: perform the reached-root check before any child candidate

The preceding read `readOriginalDemandRoot` is sourced before
candidate enumeration. Its actual recursive-empty-child control
observes the physical record at the demand root, while the older
candidate-dependent `followOriginal` correctly skips. **Do not
use that skip or the truth values of ordinary comparison marks to
decide language-level K2.** Consult spec §6.3 / K2, §4, §10.21
and I-107/I-108/I-114. This is separate from deeper nonvariable head
positions, declarations with unsupported lower information, and all
candidate/output writes.

## Target draft (to freeze before the next implementation)

For every authored file and designated original call, the original
pre-head read and exact prepared state determine either no demand
or a reached demand with its literal call/item provenance. Within
the actual finite fragment, a reached recursive item is reported
positive by a scoped root-only checker iff it has a nonempty
declared-quotient return **from the actual demanded item**. For a
reached nominal ground item the ordinary root-only result is
negative; this does not decide deeper positions. Keep gets no
child-root verdict, not negative K2 evidence about its captured
item. Non-call or unreadable bytes are not success.

- Keep `ScopedS5bOriginalFirstInspection604`,
  `ScopedS5cOriginalPayloadContinuation605`, and
  `ScopedOriginalDemandBeforeHeads605` unchanged.
- Bring the C605 field decoder to the **pre-head** read, not the
  candidate-dependent wrapper. Exact source/return port values must
  come from the same actual §10.21 assignment. Cite both directions
  of ordinary §4 comparison rather than collapsing physical IDs.
- Use the C550 declared strict return and C551 exact finite-cover
  theorem. Define the snapshot's structural arc from the decoded
  field, and prove both source-to-arc and arc-to-actual-source.
  Equality-only/cache paths cannot discharge the positive step.
- Apply the frozen type to the real recursive empty-child and
  recursive Label cases, ground Label, and the actual recursive
  Keep source. The cases where a demand was not reached are distinct
  from failed comparison or invalid input. Cross-call replays
  and wrong source/target ports remain rejected.
- Keep candidate/dictionary priority and all writes/release outside
  this root-only stage. If anything needs a decision about a more
  general graph or output-mediated root, leave that part delayed.

### Which existing interface is available

C551's `computed_cycle_in_a_faithful_finite_cover_is_exact_for_one_model551`
takes a `FixedModelQuotientCover551` and fits the **one actual solved
assignment** of this stage. Do not claim `OriginalFiniteCoverReader551`
yet: that packaged interface requires an interpretation for **every**
fitting model of its state. C605's concrete evidence does not establish
that stronger contract, and I-114 does not require inventing such a
step for this scope.

For the ordinary record fragment the one-vertex support is the
`DeclaredSame` class of the actual demanded item, not the set of all
ports and not any caller-provided cover. Both the root and actual field
target yield terms in the same class by mutual comparison of the exact
solved values. Equality hops preserve this class; they can never cross
from ordinary to nominal endpoint form. The only strict arc is the one
whose witness is the observed literal field emitted by the pre-head
reader. A successful ordinary record read with that field gives
`edge 0 0 = true`; a reached ordinary ground nominal value (still
represented here by an ordinary endpoint term) gives no such arc.
For the reverse proof of the true arc return the actual source and
target, transport equality from/to the root, and explicitly give
`extraOriginal`; do not use `ActiveNativeChild`. Model-dependent
global constraints and rules for deeper nonvariable positions remain
outside this cover. For an absent child demand use no snapshot rather
than a negative snapshot at the captured item.
