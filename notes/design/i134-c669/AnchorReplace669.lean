import AnchorCounts669

namespace Dots.I134.C669
open Dots.I134.C668
variable {I A B : Type}

def replaceAnchor [DecidableEq I] (fixed : I → Option (List A)) (t : I) (row : List A) :=
  addAnchor (clearAnchor fixed t) t row

theorem replacement_conflict_delta [DecidableEq I] [DecidableEq A] (vertices : List I)
    (distinct : vertices.Nodup) (reach : I → I → Prop) [DecidableRel reach]
    (fixed : I → Option (List A)) (t : I) (hit : t ∈ vertices)
    (before after : List A) (record : fixed t = some before) (i : I) (a : A) :
    conflicts vertices reach (replaceAnchor fixed t after) i a =
      conflicts vertices reach fixed i a - insertionPenalty reach i t a before +
      insertionPenalty reach i t a after := by
  unfold replaceAnchor
  rw [insert_conflict_count vertices distinct reach _ t hit (clear_restores_free fixed t),
    clear_conflict_count vertices distinct reach fixed t hit before record]

theorem old_penalty_is_counted [DecidableEq I] [DecidableEq A] (vertices : List I)
    (distinct : vertices.Nodup) (reach : I → I → Prop) [DecidableRel reach]
    (fixed : I → Option (List A)) (t : I) (hit : t ∈ vertices)
    (before : List A) (record : fixed t = some before) (i : I) (a : A) :
    insertionPenalty reach i t a before ≤ conflicts vertices reach fixed i a := by
  have h := insert_conflict_count vertices distinct reach (clearAnchor fixed t) t hit
    (clear_restores_free fixed t) before i a
  rw [clear_then_restore_same _ _ _ record] at h
  rw [h]
  omega

theorem replace_enables_exactly_at_last_veto [DecidableEq I] [DecidableEq A] (vertices : List I)
    (distinct : vertices.Nodup) (reach : I → I → Prop) [DecidableRel reach]
    (fixed : I → Option (List A)) (t : I) (hit : t ∈ vertices)
    (before after : List A) (record : fixed t = some before) (i : I) (a : A)
    (notYet : conflicts vertices reach fixed i a ≠ 0) :
    conflicts vertices reach (replaceAnchor fixed t after) i a = 0 ↔
      conflicts vertices reach fixed i a = 1 ∧ reach i t ∧ a ∉ before ∧ a ∈ after := by
  rw [replacement_conflict_delta vertices distinct reach fixed t hit before after record]
  by_cases good : reach i t <;> by_cases old : a ∈ before <;> by_cases new : a ∈ after <;>
    simp [insertionPenalty,good,old,new,notYet] <;> omega

theorem replacement_outside_reachable_is_inert [DecidableEq I] [DecidableEq A]
    (vertices : List I) (distinct : vertices.Nodup) (reach : I → I → Prop) [DecidableRel reach]
    (fixed : I → Option (List A)) (t : I) (hit : t ∈ vertices)
    (before after : List A) (record : fixed t = some before) (i : I)
    (far : ¬ reach i t) :
    ∀ a, conflicts vertices reach (replaceAnchor fixed t after) i a =
      conflicts vertices reach fixed i a := by
  intro a
  rw [replacement_conflict_delta vertices distinct reach fixed t hit before after record]
  simp [insertionPenalty,far]

theorem replacing_distinct_anchors_commutes [DecidableEq I]
    (fixed : I → Option (List A)) (i j : I) (different : i ≠ j) (a b : List A) :
    replaceAnchor (replaceAnchor fixed i a) j b =
      replaceAnchor (replaceAnchor fixed j b) i a := by
  funext t
  by_cases hi : t = i
  · subst t
    simp [replaceAnchor,addAnchor,clearAnchor,different]
  · by_cases hj : t = j
    · subst t
      simp [replaceAnchor,addAnchor,clearAnchor,Ne.symm different]
    · simp [replaceAnchor,addAnchor,clearAnchor,hi,hj]

theorem exact_key_reenters_ceiling_after_one_replacement [DecidableEq I] [DecidableEq A]
    [DecidableEq B] (palette : List A) (label : A → B) (vertices : List I)
    (nd : vertices.Nodup) (all : ∀ j, j ∈ vertices) (reach : I → I → Prop) [DecidableRel reach]
    (fixed : I → Option (List A)) (display : I → List B) (t : I)
    (before after : List A) (record : fixed t = some before) (i : I) (a : A)
    (previouslyVetoed : conflicts vertices reach fixed i a ≠ 0) :
    a ∈ ceilingRow palette label vertices reach (replaceAnchor fixed t after) display i ↔
      a ∈ palette ∧ label a ∈ display i ∧ conflicts vertices reach fixed i a = 1 ∧
      reach i t ∧ a ∉ before ∧ a ∈ after := by
  rw [count_ceilings_same palette label vertices all reach _ display]
  simp only [List.mem_filter,decide_eq_true_eq]
  rw [replace_enables_exactly_at_last_veto vertices nd reach fixed t (all t) before after record i a previouslyVetoed]

#print axioms replacement_conflict_delta
#print axioms old_penalty_is_counted
#print axioms replace_enables_exactly_at_last_veto
#print axioms replacement_outside_reachable_is_inert
#print axioms replacing_distinct_anchors_commutes
#print axioms exact_key_reenters_ceiling_after_one_replacement
end Dots.I134.C669
