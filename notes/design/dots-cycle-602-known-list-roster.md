# C602 fixes S5a: actual known-list method seats before any where inspection

Source: I-112, I-114–116; spec §6.2 and §6.4. Preserve all older fixed
propositions. One canonical original A2 file and an authored call are
the only external premises. No candidate table, model, chosen role,
K2 result, or output witness is an input.

**Reference.** A seat is the triple of physical role position, physical
impl position, and the impl's ordinal among earlier written impls.
Read the role statement, impl statement, and the impl's list head by
source-indexed propositions. Read method and role names directly. The
canonical grammar uses file-wide role/impl visibility and one receiver
constructor, `list`; no field, with-method, effect-row or union
competitors exist here. Do not share the candidate enumerator with this
relation. The where expectation and associated output do not appear in it.

**Execution.** From bytes and call ordinal, run S1–S4 preparation.
Use checked S3 declarations, recovering the source role from its typed
role key, and test only the list constructor of the ordinary head and
the source method. Keep each matching physical impl, even two impls of
the same role. Zero/one/many is a classification of this roster, not a
complete role resolution or dictionary. Keep the original preparation
and source identity, including output bytes, for subsequent stages.

**Frozen Prop.** For every authored file and actual call, computed
preparation succeeds, its pre-write model has the singleton list head
with the actual item type, the resulting seat list is equivalent
seatwise to the direct source relation and is strictly increasing in
impl ordinal. This cycle applies the fixed proposition to real source
examples with all premises, and checks executable results independently.
It does not attempt the universal theorem in the fixing cycle.

**Nondegenerate controls.** Actual Spare/no impl; Spare/named-head impl;
Spare/list impl; two eligible impls of the same role; matched and
mismatched literal output expectations with the same seat roster;
outputless Keep and an eligible Label whose inspected root is still
for downstream K2. The distinct selected body/output location is not
erased by equal rosters. No ambiguity is resolved by choosing the first seat.

**What comes after.** Prove relation from the ordered typed roster in
both directions, preserving ordinal order and proving the actual
ordinary receiver shape. Separate gates for physical where inspection,
K2, output equality/release, and the exact raw/write wire remain.
Do not treat a padded semantic equivalent type as a receipt for a
physical edge, inspect unused positions, or insert an interval
midpoint not present in the solved graph.
