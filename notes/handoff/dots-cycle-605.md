# Yulang cycle 605 — unchanged first inspection, actual field, and the pre-head demand

- Input branch: `integration/m1-final` at `c86329001bf87fb3d9283efadb07f925c7b97124`.
- Reread at that pin: standing orders `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`;
  inbox `0105a10afe3aa244a634e918a3b91337c120f8e6`. No STOP.
- Recovered from completed C604 (`ae3b005d73e661230f186ad00d0773fe14ebd863`).
  Reconstituted the exact focused imports from checked local predecessors and
  pinned GitHub bytes, because the previous scratch was not present on this
  selected environment. No unverified binary or source was published.
- Worked only on `work/dots-main`, with expected non-force head updates.
  Opening and +10/+20/+30/+40 heartbeats kept both published heartbeat
  locations identical. Terminal publication started at **50.01 min**.
- Initial/final workspace volume free space: approximately 4.9/4.7 GiB;
  measured separately from the scope of verification. User quota unknown.

## Closed claims and their scope

1. **Original first inspection, unchanged proposition.**
   `unchanged_scoped_s5b_original_first_inspection_holds :
   ScopedS5bOriginalFirstInspection604` derives the exact ordered roster,
   computed trace and independent source meaning from just original file
   bytes in the authored scope and a call in that file. It handles absent
   or multiple roots, no where, a where with no eligible child head, and
   an actual first read. Positive and negative marks are exhaustive and
   ordered exactly as written; named output was not a prefilter.
   `accepted_original_first_trace_has_its_written_meaning` connects the
   existing checker to that meaning (scoped source completeness/soundness).
2. **Separate structural continuation.**
   `unchanged_scoped_s5c_original_payload_continuation_holds` shows that
   the candidate-dependent first-read path decodes the actual written
   recursive record field exactly from the inspected original call;
   normal skip and invalid bytes remain distinct. Two padded copies have
   the same destination, not two real fields. The actual solution assigns
   identical type values to the distinct physical call-item and return
   ports, proved via the same solved row
   (`actual_recursive_inspection_ports_are_distinct_but_carry_equal_solved_types`).
   The verified endpoint receipt cannot be replayed in a different call
   (`a_payload_receipt_cannot_be_replayed_at_a_distinct_original_call`).
   These are supporting source/solver facts, not a principal typing claim.
3. **A real local strict return, not a language classification.**
   `exact_original_field_step_has_one_declared_structural_return`
   uses the existing C550 relation. Its positive structural edge is an
   actual decoded source field from that call, and its return hop uses
   mutual ordinary comparison of two values in the same solved assignment.
   There is no physical identity edge. If this candidate-dependent
   observer does not traverse, this *local* ordinary relation has no
   strict return. No cache loop, extra raw row, ambient interval or
   expected output is evidence. This is a scoped positive/negative
   relation witness (auxiliary), not an executable K2 verdict.
4. **Before child candidates.**
   `unchanged_scoped_original_demand_before_heads_holds` and
   `reached_original_demand_supplies_its_actual_prehead_root` now supply
   the exact where demand and actual original root independently of
   candidate enumeration. The real recursive empty-child example is
   particularly important: the old candidate observer gives no field
   continuation, yet the written demand and recursive root are present.
   Keep has no child demand. Do not convert a no-child skip to a K2
   negative. These are the source-side prerequisites for the root test,
   not a full language decision.

## Verification and publication

Official Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
Focused `lean -j 1 --trust=0 -DwarningAsError=true`: **8 fresh focused
production modules**, **25 named audited declarations**, all using only
standard Lean axioms. The locked core predecessor closure has 4,489
modules (4,371 exact matched predecessors and 118 strict source rebuilds);
B additionally compiled the independently pinned C550 dependency. Published
A/B/C sources were fetched by exact commit/blob into a separate tree and
compiled on a separately rebuilt predecessor closure. See the commands,
fixed path pins and exact output in [verification/c605](verification/c605/).
The aggregates were only appended to; whole-project Lake build and
`tools/verify-lean.sh` were **not** run.

The same previous real Rust-parser archive was replayed in Lean:
73 original calls (41 original files), including 9 recursive field
continuations, 64 nontraversals, 33 reached pre-head roots and 40
no-demand results. These are different partitions of the **same** 73,
not separate Rust-parser runs. Additional exact controls cover actual
Keep, recursive and nominal Label, recursive no-child, malformed input,
same-file recursive calls with distinct item ports, duplicate storage
paths, and mismatched coordinates. No new Rust or Yulang2 build.

Staged commits A `1a782620d66427777a7bb3461bc7fa51c91a9690`,
B `9ef5642a6df175199d07ce6e83c5d2a9a0430dab`, C `286dd1654edbfb3f3fdf15b3cc387399f7dcff84`.
This cycle touched **43 distinct paths** including heartbeats, notes,
verification logs, and aggregate import/audit additions. No main,
integration, Rust, spec, or prior fixed declaration was edited.
Staged source readbacks and the terminal cumulative comparison checked
exact paths and blobs; this is not a whole-project verification claim.

## Yulang2 / next proof

Read the Yulang2 audit's X8/X9 contrast and current spec §6.3/K2, §6.4,
§10.21 and I-107/I-108/I-114/I-115/I-116. The old execution record did
not reproduce the actual structural principal root or this where use;
it does not verify the new result. The current proof is against the
current original source model, not compatibility with the older runtime.

Next: connect the **pre-head** root read to the finite-cover cycle test
for the settled principal solution. Use the one-model C551 theorem
first, retaining the original scope and deriving both directions of
the structural edge. Then separately connect that exact root verdict
to the real K2 entry for the covered fragment. Preserve no-child,
Keep, and ground controls. No unrestricted language K2, dictionary
selection, associated output comparison, release, or full
NoFalseRejection (A2) has been established here. See
[the next root-check recipe](../design/dots-cycle-605-next-root-check.md).
