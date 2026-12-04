# C631 I-124 stage 1: raw inputs and early K2 (proved)

Integration `49bfd6c199ac246e5891d6135c96f5439a490e77` adds only the I-124
inbox and the independent C629 audit since the prior integration pin.
[Premise inventory/freeze](../i124-c631-raw-early-k2-premise-inventory.md).
Freeze commit `6d4f226ad69da0379522545f7b9062f548321440`,
goal blob `d289f5f2179a0c9c11ba04daa2b1e81096bfef84`.
The old theorem is still true as written; its C629 handoff said too much
about the *forward* hypotheses. Its fixed module and all earlier fixed
modules remain unchanged.

- Completeness `rawEarlyK2_repair_forward`, soundness
  `rawEarlyK2_repair_reverse`, aggregate
  `scoped_canonical_raw_early_k2_repair_holds631`. The authored inputs
  now have only raw declarations/rows/lexical constraints;
  `body_from_bytes_iff`, `type_from_bytes_iff` and
  `rawProducer_constructs_legacy` build the effective origins internally.
  `lexicalEnvironment` is built from the two written output equalities,
  not assumed; `holder_builds_reservation` computes source spans and the
  output-only named equation after directly identifying the written holder.
  Reverse erases those results. The ordered real inspection data is never
  a forward argument; its existence and correspondence are proved per hit
  and via mapM of all hits.
- `earlyDecision_iff` connects the pre-metadata ordinary-input scan to the
  independent authored outcome. Two same-role heads including a new valid
  `type out = rose` hit now preserve K2 in both declared orders.
  Multiple capture-only heads yield an explicit ambiguity, never an election
  determined by an output. K2's blocked reservation has no completed cyclic
  child write. `accepted_wire_has_fresh_principal_view` recovers the real
  round-1 read and graph from an accepted wire; the two K2 readings agree on
  this isolated fresh principal graph, not all raw models.
- `label_control_has_all_raw_premises` proves all premises on both included
  literal original files before applying the fixed theorem in
  `label_both_orders_apply_fixed_theorem`. The premises come from separate
  lexical, ground, read, metadata and early-graph observations, not assuming
  acceptance of an original-file report. The three malformed canonical
  negatives rule out all claimed packets and all raw source witnesses.
- Strict Lean 4.35.0, `eb6cafb`, `-j 1 --trust=0 -DwarningAsError=true`;
  60 theorem/target checks, base standard axioms only. Focused source and
  fixtures pass; old verified objects reused only for exact prior sources.
  [Audit](stage-one-final-audit.txt).
- [Replay](replay/Runtime631.lean), [additional mutations](replay/Supplemental631.lean),
  and [early-order controls](replay/EarlyOrder631.lean): 29+9+10 passing checks
  through the repaired checker. On the malformed safe default fixture the
  early K2 observation is still available and the declaration guard fails
  independently. The well-formed checker does not certify that original.
  This is not a language-level decision on which error to display first for
  a declaration-invalid file. No general Rust parser, Yulang2 runtime,
  full Lake build, or global K2 semantics is claimed.

To run the three control scripts, use their directory as working directory
and the same focused project LEAN_PATH; the original bytes are in the sibling
`fixtures/` directory. The frozen base output proof is not the full Yulang
type checker.
