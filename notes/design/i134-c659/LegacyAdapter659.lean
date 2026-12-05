import SharedGraph659

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open I133

namespace C659

def normalizeLegacyReceipt (r : Receipt) : Receipt :=
  {r with edges := r.edges.map (normalizeEdge r.argument r.head)}

theorem normalizes_legacy_receipt659 (a : ArgumentRead) (h : HeadRead) :
    normalizeLegacyReceipt (makeReceipt a h) = physicalReceipt a h := rfl

theorem normalization_does_not_change_constraints659 (r : Receipt) :
    (normalizeLegacyReceipt r).edges.map Edge.constraint = r.edges.map Edge.constraint := by
  simp only [normalizeLegacyReceipt,List.map_map]
  congr 1

def legacyBatch (p : InputRead) : List Receipt := p.loaded.map (makeReceipt p.argument)

theorem legacy_batch_repairs_to_shared_receipts659 (p : InputRead) :
    (legacyBatch p).map normalizeLegacyReceipt = (makeGraph p).receipts := by
  simp only [legacyBatch,makeGraph,List.map_map,Function.comp_def,normalizes_legacy_receipt659]

/-- Audit an old archived packet *before* repairing it. Repairing first
would erase an erroneous endpoint and could make unverified old data
look newly authentic. Both the raw roster and the fresh row-kind guard
are rebuilt from the same original occurrence. -/
def importLegacyGraph (files : List OriginalFile) (q : OriginalOccurrence)
    (raw : List Receipt) : Option SharedGraph := do
  let p ← guardedInput files q
  if raw = legacyBatch p then
    some ⟨commonFlows p.argument,raw.map normalizeLegacyReceipt⟩
  else none

theorem import_legacy_graph_exact659 (files : List OriginalFile) (q : OriginalOccurrence)
    (raw : List Receipt) (g : SharedGraph) :
    importLegacyGraph files q raw = some g ↔
      ∃ p : InputRead, SourceIngress files q p ∧ raw = legacyBatch p ∧ g = makeGraph p := by
  unfold importLegacyGraph
  constructor
  · intro h
    obtain ⟨p,found,rest⟩ := Option.bind_eq_some_iff.mp h
    split at rest
    · rename_i eq
      have mr := Option.some.inj rest
      rw [eq,legacy_batch_repairs_to_shared_receipts659] at mr
      exact ⟨p,(source_ingress_exact _ _ _).mp found,eq,mr.symm⟩
    · contradiction
  · rintro ⟨p,orig,rr,rfl⟩
    have found := (source_ingress_exact _ _ _).mpr orig
    refine Option.bind_eq_some_iff.mpr ⟨p,found,?_⟩
    rw [ite_eq_left rr,rr,legacy_batch_repairs_to_shared_receipts659]
    rfl

theorem imported_legacy_graph_has_exact_source659 {files : List OriginalFile}
    {q : OriginalOccurrence} {raw : List Receipt} {g : SharedGraph}
    (j : importLegacyGraph files q raw = some g) :
    writeReceipts files q = some raw ∧ checkGraph files q g = true := by
  obtain ⟨p,orig,rr,rfl⟩ := (import_legacy_graph_exact659 _ _ _ _).mp j
  have found := (source_ingress_exact _ _ _).mpr orig
  have input : readInput files q = some p := by
    unfold guardedInput at found
    obtain ⟨r,rr,rest⟩ := Option.bind_eq_some_iff.mp found
    split at rest
    · cases Option.some.inj rest
      exact rr
    · contradiction
  exact ⟨by simp [writeReceipts,input,rr,legacyBatch],
    (checked_graph_exact659 _ _ _).mpr ((make_graph_exact659 _ _ _).mp (by simp [runGraph,found]))⟩

theorem normalization_cannot_replace_legacy_authentication659
    {files : List OriginalFile} {q : OriginalOccurrence} {old fake : List Receipt}
    {g : SharedGraph} (valid : importLegacyGraph files q old = some g)
    (changed : fake ≠ old) : importLegacyGraph files q fake = none := by
  cases result : importLegacyGraph files q fake with
  | none => rfl
  | some g' =>
    have a := (imported_legacy_graph_has_exact_source659 valid).1
    have b := (imported_legacy_graph_has_exact_source659 result).1
    exact False.elim (changed (Option.some.inj (b.symm.trans a)))

#print axioms normalizes_legacy_receipt659
#print axioms normalization_does_not_change_constraints659
#print axioms import_legacy_graph_exact659
#print axioms imported_legacy_graph_has_exact_source659
#print axioms normalization_cannot_replace_legacy_authentication659
end C659
