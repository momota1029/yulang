# Supervisor vacuity audit (2026-12-02)

Independent read-only adversarial audit of the fixed goals G05–G21 and the I-109 stages, at `work/dots-main` a2e9b1297. Probe files in this directory are scratch Lean checked against that revision; they are references, not part of the build.

No false Lean theorem, `sorryAx`, or project axiom was found. The problems are in how some propositions are stated.

## Proved empty (closures hold only on an empty domain)
- **G13Goal (527)**: `SelectedOutputFrame526` admits only grouped / plain-syntax frames whose head tapes never allow a bare-variable head, while `RepeatedRow403` requires `d.head = binders.map Pattern.var`. The two premises are contradictory (EmptyDomains.lean, `noG13`). The 5-argument centre fixture never reaches the fixed theorem's premises.
- **G14Goal (528)**: each output needs an `OriginalProjection528` at a record-pattern head, which the same selected-frame type excludes. The hypotheses imply `outputs = []` (EmptyDomains.lean).
- G16 (530): the published two-route fixture's bare `.app` head cannot inhabit the fixed selected-frame type (fixture mismatch).

## Accepts wrong data on a genuine positive
- **G20Goal / G21Goal (550/551)**: `OldOriginalSelected` never inspects `r.writes`; verdict children are existential. On a genuine positive (fitting model, nonempty window), both whole checkers still accept when the write list is replaced by ANY list (JointPositive.lean).
- **G21**: `G21SlotSupply.exact` reflects the caller's `written`, and `semantics` never relates endpoints to `raw`. A nonempty supply substituting `.app 20 []` at one position turns a rejected four-position tape into an accepted one (PositiveControls.lean).

## Weak provenance
- **OriginalSourceLedgerProducerGoal561/562**: an authored event carries only `rawOrdinal`, `row`, and physical placement; any output event supplies those, so a row can enter through the authored lane with no completion marks (PositiveControls.lean).
- G04Entry (560) signed branch = `decide` of `SignedEntryMeaning560` via `Classical.propDecidable`; G07 split producer (517/564) encodes an already-exact report and chooses its events classically. Both are propositional closures; executable forms remain open.

## Coverage not required at the first reader boundary
G05/G06 (external meaning/allowed/known can be empty), G10 (an all-`none` reader makes every seat vanish), G16 (route list may omit eligible routes), G17 (off-table reachable cells can disappear), G18 (catalogue exactness is assumed), G19 (conflict bit is an input). Later checker equivalences preserve these omissions.

## Judged substantive
GD1 (557/558), G03b (565/566), SourceSupply507, G07Goal515, G08Goal (finite checkers), G11, G12, G20NativeEndpointGoal534.

## Probe files
Missing when this note was committed (the source job scratch directory `worker-qU9ut8` no longer exists): EmptyDomains.lean, JointPositive.lean, PositiveControls.lean, AdversarialAudit.lean.
