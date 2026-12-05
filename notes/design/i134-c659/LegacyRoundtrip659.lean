import LegacyAdapter659

open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open I133

namespace C659

/-- Downgrade only from an exact physical graph; don't blindly replace
a reported site with the binder. Retain the order of the old roster. -/
def exportLegacyGraph (files : List OriginalFile) (q : OriginalOccurrence)
    (g : SharedGraph) : Option (List Receipt) :=
  if checkGraph files q g then writeReceipts files q else none

theorem export_legacy_exact659 (files : List OriginalFile) (q : OriginalOccurrence)
    (g : SharedGraph) (raw : List Receipt) :
    exportLegacyGraph files q g = some raw ↔ importLegacyGraph files q raw = some g := by
  constructor
  · intro exp
    unfold exportLegacyGraph at exp
    split at exp
    · rename_i pass
      obtain ⟨p,orig,_,flows⟩ := written_graph_preserves_order659
        ((checked_graph_exact659 _ _ _).mp pass)
      have rr := (source_ingress_exact _ _ _).mpr orig
      have legacyP : importLegacyGraph files q (legacyBatch p) = some (makeGraph p) :=
        (import_legacy_graph_exact659 _ _ _ _).mpr ⟨p,orig,rfl,rfl⟩
      have available := (imported_legacy_graph_has_exact_source659 legacyP).1
      have rawEq := Option.some.inj (available.symm.trans exp)
      have graphEq := (make_graph_exact659 _ _ _).mpr ((checked_graph_exact659 _ _ _).mp pass)
      have unique : g = makeGraph p := Option.some.inj (graphEq.symm.trans (by simp [runGraph,rr]))
      rw [← rawEq,unique]
      exact legacyP
    · contradiction
  · intro imported
    obtain ⟨w,c⟩ := imported_legacy_graph_has_exact_source659 imported
    simp [exportLegacyGraph,c,w]

theorem physical_legacy_roundtrip659 {files : List OriginalFile} {q : OriginalOccurrence}
    {g : SharedGraph} (checked : checkGraph files q g = true) :
    (exportLegacyGraph files q g).bind (importLegacyGraph files q) = some g := by
  obtain ⟨p,orig,_,_⟩ := written_graph_preserves_order659 ((checked_graph_exact659 _ _ _).mp checked)
  have eq := (by
    have r : runGraph files q = some g :=
      (make_graph_exact659 _ _ _).mpr ((checked_graph_exact659 _ _ _).mp checked)
    have s : runGraph files q = some (makeGraph p) := by
      simp [runGraph,(source_ingress_exact _ _ _).mpr orig]
    exact Option.some.inj (r.symm.trans s) : g = makeGraph p)
  have imp := (import_legacy_graph_exact659 _ _ _ _).mpr ⟨p,orig,rfl,eq⟩
  have exp := (export_legacy_exact659 _ _ _ _).mpr imp
  exact Option.bind_eq_some_iff.mpr ⟨legacyBatch p,exp,imp⟩

theorem legacy_physical_roundtrip659 {files : List OriginalFile} {q : OriginalOccurrence}
    {raw : List Receipt} {g : SharedGraph} (imported : importLegacyGraph files q raw = some g) :
    (importLegacyGraph files q raw).bind (exportLegacyGraph files q) = some raw :=
  Option.bind_eq_some_iff.mpr ⟨g,imported,(export_legacy_exact659 _ _ _ _).mpr imported⟩

#print axioms export_legacy_exact659
#print axioms physical_legacy_roundtrip659
#print axioms legacy_physical_roundtrip659
end C659
