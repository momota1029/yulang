# I-127 / C640: pre-freeze guard and grouping audit

Authorization is from the agreed supervisor inbox on `integration/m1-final`,
not a bare chat reaction or a value inferred from old approvals.
[Commit 925be4f375bcd783d2766d23c502b3f26c3442a0, inbox lines 1516–1520](https://github.com/momota1029/yulang/blob/925be4f375bcd783d2766d23c502b3f26c3442a0/notes/plan/dots-inbox.md#L1516-L1520):
「**承認: 持ち主と監督役は、質問のとおりの最小の修理を承認する。**」
The two requested groups are at lines 1524–1525. Lines 1535–1536 retain
the I-126 count excluding cycles 636–639 and require waiting for the
supervisor's audit before I-125.

## Guard inventory, before the new freeze

| Guard, data or clause | Actual check or interpretation | Consequence; what is not assumed |
|---|---|---|
| `check635 bytes q c w = true` | `decodeTrial` on unique whole bytes, then `run635 f q`, then full pair comparison | The byte witness, occurrence, port tape, body/default, release, election and projection phase must all agree; no unchecked winner is used. |
| `CanonicalMulti bytes q f` | exact UTF-8 re-emission, row framing and occurrence; existing lexical and declaration partition conditions | This is a written-file relation in B, not a successful solver certificate. A already closes the scoped byte correspondence. |
| `RawAuthored635 f p x l r` | existing projection, producer declaration and release prelude, recursion/annotation, two written input shapes, lane conditions, each two-position impl's declarations/body/where guards | Same independent witness as C635. No candidate, chosen member, projection arrival, model or output-based route is supplied. |
| `j`; targeted `recoverPhysical635` | wire has exactly two positions; find seat at row j; eligible visit vector; row is an impl; exactly two own head sites; both recomputed receipts match | An absent/altered seat, endpoint or head-span cannot become a packet. Role/decl indices, both physical input loci, and both two-position demand spans are retained. |
| `AuthPhysical635 f l r j pair` | independent written two-head matching and both written non-misses; literal pair identity | Only proven-existing eligible packets enter the slot/model clauses. Eligibility is not success of a role goal; K2 is not decided here. |
| Slot collision or assignment | the existing `pair.slot` ranks the two actual physical IDs; demand and anchor sites retain their roles and written order | Injectivity and both valuation transports are conclusions; no fitted model is required of either arbitrary valuation. |
| `PhysicalAssignment635 pair v s` | equality of the eight generated slot assignments to the exact physical keys | It guards the **entire** first model iff, including its inverse. Alien solver valuations do not become source witnesses. |
| `ShapeAnchored635 pair v inputMeaning demandMeaning` | anchor values equal interpretations of the exact input sites and owning role/declaration/demand sites | Together with the assignment bridge it guards the **entire** second iff. Output and K2 are untouched; no new shape semantics are imposed. |

## Audit of every frozen I-126 proposition

- `ScopedWrittenOnlyMultiI126635` (`…I126Raw635.lean:93–99`): the two
  byte-level implications are separately parenthesized conjuncts. Their
  existential conclusions use conjunction, not an ungrouped iff.
  `AnswerWritten635` (84–88) has a separately parenthesized
  phase iff and no implication in either operand. The supporting
  `WrittenDecls635`, `RawAuthored635`, `ElectionWritten635`, and
  `PortsWritten635` (8–30, 75–82) contain no implication-to-iff sequence.
- `ScopedPhysicalModelBridgeI126635` (`…I126Physical635.lean:131–146`):
  the recovery iff at 135 already has its own binder and grouping;
  outer checked-byte, authored-file and eligible-packet guards do not
  occur to the left of that iff. The slot-injectivity implication at
  137 ends in a conjunction. The transports at 138–139 end in
  existentials. The only misgrouped iff nodes are 140–142 and 143–146.
  In the latter the assignment and shape-anchor guards both scope
  only the left side in the original parsing. `AuthPhysical635` (37–41),
  `PhysicalMeaning635`, `PhysicalAssignment635`, `ShapeAnchored635`,
  and `RecoveredTypes635` (94–125) have no implication-to-iff sequence.
- `ScopedWrittenAndPhysicalI126635` (150–151) is the conjunction of
  those two named statements. It has no independent precedence issue;
  its old right conjunct is still false.

The new B is the literal old declaration body with two pairs of
parentheses inserted. Removing only those pairs and restoring its old
name reproduces the original declaration byte for byte. The conjunction
changes only its name and the name of the right conjunct. A, the old
B, old conjunction, and their counterexample files remain unchanged.
