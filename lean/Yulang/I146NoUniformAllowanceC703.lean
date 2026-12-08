import Yulang.I146MaskedActualHandoffC703

/-! Row-level necessity of the new per-port allowance. This does not
rule out arbitrary alternative type encodings; it rules out a single
fixed allowance imposed uniformly at the actual residual ports. -/
namespace Yulang.I146.C703.Masks

open Common (Occurrence Row rowLe rowJoin rowEmpty)
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C697.Tail (allHandled)
open Yulang.I146.C698.Shared.Assembly (Port)

def onePort (p : α) (o : Occurrence) : α → Computation :=
  fun i => (.bottom,fun x => i=p ∧ x=o)

theorem one_occurrence_at_one_port_is_removed_iff_that_port_allows_it [DecidableEq α]
    (xs : List (Entry α)) (p : α) (occ : Occurrence) (there : p ∈ xs.map Prod.fst) :
    rowLe (rows (onePort p occ) xs) rowEmpty ↔ allHandled (heads xs p) occ := by
  rw [union_of_masked_port_rows_has_the_exact_shared_tail_constraint]
  constructor
  · intro all
    rcases all p there occ ⟨rfl,rfl⟩ with removed | none
    · exact removed
    · cases none
  · intro removed q _ o hw
    obtain ⟨rfl,rfl⟩ := hw
    exact .inl removed

theorem different_capture_observations_rule_out_a_uniform_allowance [DecidableEq α]
    (xs : List (Entry α)) (p q : α)
    (left : p ∈ xs.map Prod.fst) (right : q ∈ xs.map Prod.fst) (occ : Occurrence)
    (yes : allHandled (heads xs p) occ) (no : ¬ allHandled (heads xs q) occ) :
    ¬ ∃ H : Row, ∀ env : α → Computation,
      rowLe (rows env xs) rowEmpty ↔ ∀ i ∈ xs.map Prod.fst, rowLe (env i).2 H := by
  rintro ⟨H,uniform⟩
  have removedAtP := (one_occurrence_at_one_port_is_removed_iff_that_port_allows_it xs p occ left).mpr yes
  have belongs : H occ := (uniform (onePort p occ)).mp removedAtP p left occ ⟨rfl,rfl⟩
  have sameAtQ := (uniform (onePort q occ)).mpr (fun _ _ o ⟨_,eq⟩ => eq.symm ▸ belongs)
  exact no ((one_occurrence_at_one_port_is_removed_iff_that_port_allows_it xs q occ right).mp sameAtQ)

theorem the_real_mixed_trace_cannot_be_read_by_one_uniform_row_head :
    let xs := Yulang.I146.C703.MaskedReader.previousMixedShape.entries 0
    ¬ ∃ H : Row, ∀ env : Port 1 → Computation,
      rowLe (rows env xs) rowEmpty ↔ ∀ i ∈ xs.map Prod.fst, rowLe (env i).2 H := by
  let xs := Yulang.I146.C703.MaskedReader.previousMixedShape.entries 0
  have first : Port.site (n := 1) 0 ∈ xs.map Prod.fst := by decide
  have other : Port.site (n := 1) 1 ∈ xs.map Prod.fst := by decide
  refine different_capture_observations_rule_out_a_uniform_allowance xs _ _ first other (71,[0,0]) ?_ ?_
  · exact Yulang.I146.C703.MaskedReader.zero_weight_must_hold_in_every_coordinate_not_just_the_first.1
  · change ¬ allHandled [72] (71,[0,0])
    rw [Yulang.I146.C698.Shared.visible_member]
    simp

end Yulang.I146.C703.Masks
