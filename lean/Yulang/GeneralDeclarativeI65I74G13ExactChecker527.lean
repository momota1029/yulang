import Yulang.GeneralDeclarativeI65I74G13CenterTape527

namespace Yulang.GeneralDeclarativeI65.I72.OriginalCenters527

variable {Arg : Type}

theorem the_same_actual_later_position_cannot_supply_two_distinct_center_receipts527
    (center : Arg → Nat) (bs : List Nat) (args : List Arg)
    {a b : CenterReceipt527} (left : FromExactOriginalPosition527 center bs args a)
    (right : FromExactOriginalPosition527 center bs args b) (same : a.later = b.later) : a = b := by
  have x := (read_center_receipt_is_exactly_the_original_later_position527 center bs args a.later a).mpr ⟨rfl,left⟩
  have y := (read_center_receipt_is_exactly_the_original_later_position527 center bs args a.later b).mpr ⟨same.symm,right⟩
  exact Option.some.inj (x.symm.trans y)

theorem exact_center_tapes_have_no_duplicate_receipts527 {center : Arg → Nat} {bs : List Nat}
    {args : List Arg} {rs : List CenterReceipt527} (valid : ExactCenterTape527 center bs args rs) :
    rs.Nodup :=
  valid.1.imp fun h same => by
    subst same
    exact Nat.lt_irrefl _ h

theorem one_exact_ordered_center_tape_for_the_same_original_source527
    {center : Arg → Nat} {bs : List Nat} {args : List Arg} {a b : List CenterReceipt527}
    (x : ExactCenterTape527 center bs args a) (y : ExactCenterTape527 center bs args b) :
    a = b := by
  have h : ∀ r, r ∈ a ↔ r ∈ b := fun r => (x.2 r).trans (y.2 r).symm
  have perm := (List.perm_ext_iff_of_nodup
    (exact_center_tapes_have_no_duplicate_receipts527 x)
    (exact_center_tapes_have_no_duplicate_receipts527 y)).mpr h
  apply List.Perm.eq_of_pairwise (le := fun r t => r.later < t.later ∨ r = t) _ (x.1.imp .inl) (y.1.imp .inl) perm
  intro i j _ _ l r
  rcases l with l|eq
  · rcases r with r|eq
    · exact False.elim (Nat.lt_asymm l r)
    · exact eq.symm
  · exact eq

def checkOrderedCenterTape527 (center : Arg → Nat) (bs : List Nat) (args : List Arg)
    (claimed : List CenterReceipt527) : Bool :=
  decide (claimed = produceCenterTape527 center bs args)

theorem center_checker_rejects_each_missing_extra_reordered_or_forged_receipt527
    (center : Arg → Nat) (bs : List Nat) (args : List Arg) (claimed : List CenterReceipt527) :
    checkOrderedCenterTape527 center bs args claimed = true ↔ ExactCenterTape527 center bs args claimed := by
  have exactProduced := produce_center_tape_has_every_original_repetition_in_source_order527 center bs args
  rw [checkOrderedCenterTape527,decide_eq_true_eq]
  exact ⟨fun h => h.symm ▸ exactProduced,fun h => one_exact_ordered_center_tape_for_the_same_original_source527 h exactProduced⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalCenters527
