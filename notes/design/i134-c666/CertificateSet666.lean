import DecodeFlow666

namespace Dots.I134.C666
open Dots.I134.C665 Yulang.Effects Yulang.RowFlowSchemes

abbrev CodeRow := Yulang.Effects.Row ShippedEffect

theorem unpack_possible_iff_all (row : CodeRow) :
    (unpackRow row).isSome = true ↔ ∀ e ∈ row, (unpackOccurrence e).isSome = true := by
  induction row with
  | nil => simp [unpackRow]
  | cons o r ih =>
    simp only [List.mem_cons,forall_eq_or_imp]
    by_cases ho : (unpackOccurrence o).isSome = true
    · obtain ⟨x,q⟩ := Option.isSome_iff_exists.mp ho
      simp only [unpackRow,List.mapM_cons]
      rw [q]
      cases ht : unpackRow r with
      | none =>
        have e : r.mapM unpackOccurrence = none := ht
        simp [ht] at ih
        simp [e,ih]
      | some tail =>
        have e : r.mapM unpackOccurrence = some tail := ht
        simp [ht] at ih
        simpa [e] using ih
    · cases e : unpackOccurrence o with
      | none => simp [unpackRow,List.mapM_cons,e]
      | some x => simp [e] at ho

theorem valid_under_equal_members (v w : Valuation n CodeRow)
    (membership : ∀ i o, o ∈ v i ↔ o ∈ w i) :
    validateValuation v = validateValuation w := by
  have ex : (validateValuation v = true) ↔ (validateValuation w = true) := by
    simp only [validateValuation,List.all_eq_true, List.mem_finRange,true_implies,unpack_possible_iff_all]
    constructor
    · intro h i o m
      exact h i o ((membership i o).mpr m)
    · intro h i o m
      exact h i o ((membership i o).mp m)
  exact Bool.eq_iff_iff.mpr ex

theorem pointwise_of_members (v w : Valuation n CodeRow)
    (eq : ∀ i o, o ∈ v i ↔ o ∈ w i) :
    PointwiseEquivalent (rowAlgebra ShippedEffect) v w := by
  exact fun i => ⟨fun o => (eq i o).mp,fun o => (eq i o).mpr⟩

theorem checked_model_under_equal_members (p : Problem n) (v w : Valuation n CodeRow)
    (eq : ∀ i o, o ∈ v i ↔ o ∈ w i) : modelsCheck p v = modelsCheck p w := by
  have equiv := pointwise_of_members v w eq
  have equiv' := pointwise_of_members w v (fun i o => (eq i o).symm)
  exact Bool.eq_iff_iff.mpr (by
    rw [models_check_exact,models_check_exact]
    exact ⟨fun h => models_equivalent _ p v w h equiv,
      fun h => models_equivalent _ p w v h equiv'⟩)

/-- Admission is invariant under any set-equivalent finite rows. The key
of this comparison is the whole coded occurrence, including barriers, not
the family label alone. No order or multiplicity is lost from the separately
checked exact receipt encoding. -/
theorem certificate_under_equal_members (p : Problem n) (v w : Valuation n CodeRow)
    (eq : ∀ i o, o ∈ v i ↔ o ∈ w i) : acceptCertificate p v = acceptCertificate p w := by
  rw [acceptCertificate,acceptCertificate,valid_under_equal_members v w eq,
    checked_model_under_equal_members p v w eq]

theorem certificate_under_row_permutations (p : Problem n) (v w : Valuation n CodeRow)
    (eq : ∀ i, (v i).Perm (w i)) : acceptCertificate p v = acceptCertificate p w :=
  certificate_under_equal_members p v w fun i _ => (eq i).mem_iff

theorem certificate_erase_exact_duplicates (p : Problem n) (v : Valuation n CodeRow) :
    acceptCertificate p (fun i => (v i).eraseDups) = acceptCertificate p v :=
  certificate_under_equal_members p (fun i => (v i).eraseDups) v
    (fun _ _ => List.mem_eraseDups)

theorem keeping_invalid_duplicate_never_passes (p : Problem n) (v : Valuation n CodeRow)
    (slot : Fin n) (bad : Occurrence ShippedEffect) (member : bad ∈ v slot)
    (invalid : unpackOccurrence bad = none) :
    acceptCertificate p (fun i => (v i).eraseDups) = false := by
  rw [certificate_erase_exact_duplicates]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [acceptCertificate,Bool.and_eq_true] at h
  have valid := h.1
  have every := List.all_eq_true.mp valid slot (List.mem_finRange slot)
  have should := (unpack_possible_iff_all _).mp every bad member
  simp [invalid] at should

#print axioms unpack_possible_iff_all
#print axioms valid_under_equal_members
#print axioms pointwise_of_members
#print axioms checked_model_under_equal_members
#print axioms certificate_under_equal_members
#print axioms certificate_under_row_permutations
#print axioms certificate_erase_exact_duplicates
#print axioms keeping_invalid_duplicate_never_passes

end Dots.I134.C666
