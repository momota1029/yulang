import Yulang.GeneralDeclarativeI65I74G07RecordShellMask512

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open CommonNominalFullCarrier (Ty Equivalent)
open GeneralDeclarativeExactDelete337 (subtract recordShell)
open GeneralDeclarativeExactDeleteFinite337 (remaining)

theorem structural_subtraction_composes_by_union_on_every_regular_type512
    (first last : List Nat) (t : Ty) :
    subtract last (subtract first t) = subtract (first++last) t := by
  induction t with
  | union a b ia ib => simp [subtract,ia,ib]
  | inter a b ia ib => simp [subtract,ia,ib]
  | mask hs a ih => simp [subtract,ih,the_hidden_label_filter_composes_before_or_after_semantic_subtraction512]
  | record k p tail ih =>
    by_cases f : k ∈ first <;> by_cases l : k ∈ last <;>
      simp [subtract,f,l,ih,
        subtract_commutes_with_the_original_record_shell_even_at_bottom512]
  | recordDefault k tail p ih =>
    by_cases f : k ∈ first <;> by_cases l : k ∈ last <;>
      simp [subtract,f,l,ih,
        subtract_commutes_with_the_original_record_shell_even_at_bottom512]
  | _ => rfl

theorem subtract_depends_on_the_actual_label_set_not_the_mask_list_presentation512
    (first last : List Nat) (same : ∀ k, k ∈ first ↔ k ∈ last) (t : Ty) :
    subtract first t = subtract last t := by
  induction t with
  | union a b ia ib => simp [subtract,ia,ib]
  | inter a b ia ib => simp [subtract,ia,ib]
  | mask hs a ih =>
    have keep : remaining first hs = remaining last hs := by
      unfold remaining
      congr 1
      funext k
      by_cases used : k ∈ first
      · have other := (same k).mp used
        simp [used,other]
      · have other : k ∉ last := fun found => used ((same k).mpr found)
        simp [used,other]
    simp [subtract,keep,ih]
  | record k p tail ih => simp [subtract,ih,same k]
  | recordDefault k tail p ih => simp [subtract,ih,same k]
  | _ => rfl

theorem semantic_mask_composition_is_order_independent_without_reordering_retained_fields512
    (first last : List Nat) (t : Ty) :
    subtract last (subtract first t) = subtract first (subtract last t) := by
  rw [structural_subtraction_composes_by_union_on_every_regular_type512,
    structural_subtraction_composes_by_union_on_every_regular_type512]
  exact subtract_depends_on_the_actual_label_set_not_the_mask_list_presentation512 _ _
    (fun k => by simp [or_comm]) t

theorem semantic_mask_is_strictly_idempotent_for_the_existing_operator512
    (keys : List Nat) (t : Ty) :
    subtract keys (subtract keys t) = subtract keys t := by
  rw [structural_subtraction_composes_by_union_on_every_regular_type512]
  exact subtract_depends_on_the_actual_label_set_not_the_mask_list_presentation512 _ _
    (fun k => by simp) t

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
