# I-134 pre-freeze: equal regular value does not move a physical occurrence

This is independent preliminary work while I-137 waits for the actual
parser comparison. It does not change or fix the main I-134 statement,
start its three-cycle window, or extend its signed/native/value scope.

C660 interprets a guarded one-field edge as a regular-record state.
That state uses the *field label*, not the original numeric cycle id.
Thus two independently authored, differently numbered physical graphs
can give definitionally the same interpreted record if their field
labels coincide. The reader nonetheless refuses to interpret the
other graph's numeric source occurrence. A genuine record-variable
capture at child index 0 must still carry the original graph's id.

The paired authored-prelude statement is conditional: its labelled
back-edge facts are derived via the existing independent C660 source
relation. It does not claim that a fresh authored example with the same
label and different ids has been assembled. The separate one-edge
shift is a synthetic graph-level control, not an admissible original
allocation event. This complements C660's different original label
and wrong id contrasts (their code and frozen inputs were not edited).

Use at the outer guard inventory: keep the same source receipt/path
obligation even when both finite row and regular value interpretations
coincide. Do not replace a source condition by extensional equality
of checked values or by existence of a suitable semantic assignment.

Verification: official Lean 4.35.0, strict direct check of five
declarations with only standard axioms. The local build rebuilt the
76 named dependencies against the already strictly checked C651
object graph and compared each source blob to the prior immutable
work/dots-main snapshot 569b1c9c73d4854aeefb8a38320fce9c3d9e24a4.
No whole Lake, Rust compiler or Yulang2 result is included.
