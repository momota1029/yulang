# I-134 C660: actual K2 source application and record interpretation

No outer I-134 proposition is frozen here. C659's original reader
and physical row graph are unchanged. C660 adds an exact source
application and an audited one-field view of the first ordinary value.

## The K2 pair changes one authored line

The entry is the **same archived 567-byte** `ordinary-kept.yu` used in
C656/C659. It uses its original producer, the reconstructed recursive
return, and the same terminal call. The directly loaded child is the
original `ingress-public.yu` with one line inserted:
`where L('a, a = e)`. This is the checked 71-byte
[child](fixtures/ordinary-k2-child.yu), not a prepared candidate.

| Site | Byte interval |
|---|---:|
| Original call, `e.yu` | [543,566) |
| Implementation head, `h.yu` | [0,28) |
| Distinct row binder, `h.yu` | [24,26) |
| Inserted where, `h.yu` | [29,51) |
| Original member name as written in this child, `h.yu` | [62,63) |

The inserted clause inspects the captured ordinary `'a`; it does not
turn the covariant row variable `'r` into a value or affect the incoming
`E` constraint. The literal Lean proof follows independently framed
child/entry bytes, typed where admission, actual prior producer, early K2,
retained release and the same head's physical row receipt. It proves why
an actual typed K2 has no dictionary, not why the syntax failed.
`ReleaseStable660.lean` checks that the changed and archived subjects
retain exactly the same original two type and two body token windows,
not merely two unrelated successful releases.

A pure-callback control removes the effect lower set without erasing
the first-position K2. Separately making the loaded head private and
giving it a wrong method name still yields the static diagnostic
before ordinary election; raw row admission does not authorize a
typed report.

## Loaded versus visible

`VisibilityLedger660.lean` proves that any independently authenticated
typed ordinary report contains *all* loaded heads in source order.
Filtering its physical receipts by original visibility gives exactly the
ordered ordinary election input. A hidden head has an authentic physical
receipt but no visible candidature, even when no head is selected.
`AttachmentLedger660.lean` proves the complementary boundary:
for an accepted report, a physical graph is attached exactly for a
typed ordinary result and is the independently checked raw graph.
An earlier upper result or original static diagnostic cannot gain an
ordinary graph merely because the source can also be read as raw rows.
`WhereKind660.lean` proves that all loaded and authenticated where
clauses exclude the distinct row binder from ordinary value arguments.
The literal negative control substitutes `'r` for `'a` in the child:
the ordinary report cannot be rebuilt and cannot be borrowed, even
though the raw row graph is unchanged.
`NonBorrow660.lean` proves the complementary anti-borrowing check:
if two independently accepted ordinary reports differ in their selection
outcome, neither full report is accepted on the other original subject.
Coinciding physical row graphs do not change this conclusion.
`LiteralAntiBorrow660.lean` applies that theorem in the kernel to the
two actual archived and inserted-where subjects: both physical graphs
are identical while each rejects the other full report.
A separate pair of previously archived originals instead has the
*same* kept head, physical row graph, and retained release; missing
one associated output prevents the bounded dictionary. The original
checker accepts both appropriate reports but never the other's.
`ReadinessGuard660.lean` proves the general case abstractly, and
`DeferredRuntime660.lean` checks these original bytes.
See the [working guard crosswalk](guard-crosswalk.md); this is not a freeze.

## First ordinary value

The [audited library view](../../../lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I134RecordView660.lean)
uses an independently recovered single labelled recursive edge. The
item is a guarded one-node **regular record block** that unfolds to
the same labelled record, not a nominal atom or an arbitrary constant.
The outer receiver is a separate record. On the demand side recover the
written one-field variable capture at path [0], and reconstruct the
pattern's outer record around that same item. Finite-depth width separates
different outer labels. C590 previously demonstrated literal label-key
injectivity and the related width argument for Unit; C660 uses the
method for the original outer wrapper.

The accepted ready control uses the same actual producer. Both checked
original first-position windows generate the same concrete regular
record; no default in the semantic read wrappers is used at those
windows. The generated joint model is then satisfiable with a specified
actual row exactly when it contains `E`. This is not a general
source-to-model algorithm for other pattern fragments, a new language
rule, compiler parity, or principal type theorem.

`ReadyDomain660.lean` recovers equality of the record labels from the
actual original selection on any authenticated ready report in this
fragment; label agreement is not an extra input. `RecordModels660.lean`
then proves that the fixed incoming row of any such report has a joint
model with these concrete regular anchors exactly when it includes
its authored lower effect set. The resulting statement still belongs
only to the single-record variable-capture subfragment.

Run [the focused replay](replay-focused.sh) under Lean 4.35.0 with prior
verified base module objects. The fixture hashes and declaration audit
are part of the replay.
