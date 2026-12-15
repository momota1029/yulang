# Yulang dots cycle 498 — I-101, standalone audits and original G06 where inputs

## Authority and boundary

Started 2026-11-28 21:30:36 UTC. Read frozen `integration/m1-final` at `46cf6f91fd34dce95eb28aa4c81a4e8939bd24b9`, standing blob `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`, and I-101 blob `b9fd02137350cb0d144866f08b5c2a40557250f4`. Work started from cycle 497 `06562ed670222f84a1b3cefe45360084e772f789`. Only `work/dots-main` was updated; no change to supervisor branch, G04Entry, G05, G07, or the verifier. I-101 accepts the original G05 theorem and retains its production entrypoints. We did not repeat the whole reverse census.

## I-101 audit repair

Removed the 16 assigned Audit-to-Audit edges. Shared inputs live in nine fixture modules; assertions in the 17 touched audit files remain executable or printable. All 116 prior axiom-print commands and the existing C414 evaluation retained byte-identical output in the old and new targeted comparisons. The exact removals are recorded in [the supervisor manifest](dots-cycle-498-audit-import-removal-manifest.md). The deleted lines are relocated fixtures/imports or redundant audit plumbing: no original theorem, Lean file, or production entry was removed. The pinned verifier was not changed; the manifest is supplied for supervisor review.

## G06, fixed but not yet proved

[`G06Goal`](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G06Goal498.lean) is a checked `Prop`, not an axiom or a theorem proved in this cycle. The specification keeps the old Flat481 reading separate, prioritizes raw original K2 before malformed attachment, and requires an independently authored original frame, usable typed conflict, or completion support as appropriate. The exact where case uses the real original role, clause and child-argument positions, retains the same model across the enclosing clause's arguments, and distinguishes original lower readiness from actual child issuance.

- B: Recursive normalized open-use checker and soundness/completeness; original frame/roster/clause/child lookups; literal where arguments linked to independently bounded physical captures; actual two-role example rather than singleton source geometry.
- C: Local executable wire check, typed mismatch and completion support; soundness and completeness under named checked-input and additional correlation conditions; raw K2 stays first on corrupt physical input. No authority is inferred merely from a successful read.
- D–F: Construct the original model for a singleton open record with an arbitrary lexical field, all three physical modes, and literal where arguments. The audited two-role example has owner 77 behind alias (9\to2); unrelated 890 leaves the same original where key delayed, whereas 77 makes it ready. Existing constructor terminal data suffices; the new usable row is the alias, not a new constructor row. An independently designated source frame verifies the full local round trip for this example; stale pending and forged locations/tokens are rejected.
- G: At the same original roster index, an actually correlated candidate and an independently typed positive mismatch cannot coexist in a fitting state. This makes no claim about differently indexed candidates.
- H: A mixed list of literal where arguments and one-stage two-variable compound records supplies exact lower/center/upper structural reads with lexical bounds, and reconstructs `All₂ WhereArg` in the same fitting model. The real second-clause example for role 8 uses path `[91,1]` and fresh physical IDs `[30,31,32]`; deleting the upper row makes the read fail at the same source location. This does not cover recursive compound arguments/aliases or establish compound child readiness or issuance.

## Remaining

General exact correlated reads under the stated G06 inputs must replace the local extra correlation condition, including recursive ordinary compound/alias source paths. Original lower ready/delayed, candidate election, dictionary evidence, and actual child issuance remain separate. This cycle neither claims the full G06 theorem nor unfreezes unrelated goals. In the next authorized cycle extend the original-frame compound read with exact mode and authoring evidence rather than repeating the literal or two-role fixtures.

## Verification and publication

- Old baseline: 28 focused Audit roots, exact Lean 4.35.0 (4,606 source closure; 3,636 pinned C337 modules restored; 970 rebuilt). Revised A: 17 old Audit files plus the fixed Goal, 33 freshly compiled within that strict replay. Repaired outputs match the old outputs (combined SHA-256 `82d856d21fe61f0234cbba975ed0072a97b002f852add24fe0a01f36231c517f`). Final source search for Audit-to-Audit imports had no matches.
- New results: all 10 focused Lake audit targets passed, with separately pinned strict replay (`--trust=0 -DwarningAsError=true`) and byte-identical local and pinned output for 63 distinct inspected declarations. Only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`, no custom axiom.
- Replayed pinned checkpoints A `18fde0ec2fde50e707617c59dd1af7d2897df379`, B `7a2bc3c9adfed20d5a0f70168a09f1e6aeb0d617`, C–H `451cafff39264d7c17b7964999b1bcf88b82cfae`. Published replay log SHA-256: A `6bff1a389c652f78f406eb609ebdc3b32591385a6d147b2eedd03ad8efaa3477`, B `4990e364669e736640e4aa7e600e6323c2a11512721fe7f1545ae7fcbd217d97`, C–H `54b53eb493aca229fbfe428bab56868f167d0d77eb8f811f3f0deb6c881dfde0`. PASS pinned, 7 independent targets, 13 newly compiled modules.
- Cumulative scope before this handoff: 64 paths, 45 additions and 19 modifications; 1,025 old lines removed only in the 17 approved Audit files (excludes replacement of heartbeat). Zero files removed. C498 final adds this handoff only and completes the heartbeat. No workspace-wide Lake build, supervisor verifier, CI, or language runtime claim.
